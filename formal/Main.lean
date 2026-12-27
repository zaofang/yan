import YanCore

open YanCore

def usage : String := "usage: yancore run FILE | yancore check FILE | yancore clean FILE"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["run", file] =>
    let src ← IO.FS.readFile file
    match parse src with
    | .error e =>
      IO.eprintln s!"yancore: not supported yet: {e}"
      return 2
    | .ok m =>
      -- `yan run` checks first (R901)
      if let bad@(_ :: _) := e602 m then
        for n in bad do IO.eprintln s!"error[E602]: recursive function `{n}` has no `decreases` clause"
        return 1
      -- and reports a break of the view rules (E414) or of the caller's borrow (E402, 4.5)
      if !(m.viewsOk && m.borrowOk) then
        for (n, e) in m.viewErrors do IO.eprintln s!"error[E414]: `{n}` {e}"
        for (n, e) in m.borrowErrors do IO.eprintln s!"error[E402]: `{n}` {e}"
        return 1
      let (o, out) := runMain m
      let stdout ← IO.getStdout
      for line in out do stdout.putStrLn line
      match o with
      | .ok => return 0
      | .failed => IO.eprintln "yancore: main failed"; return 1
      | .panicked k => IO.eprintln s!"panic: {k}"; return 101
      | .unsupported w => IO.eprintln s!"yancore: not supported yet: {w}"; return 2
  | ["check", file] =>
    -- T1's checker, the view rules (4.5) and the caller's borrow (4.5 with 4.3): exit 0 if the
    -- module passes all three, 1 if not, 2 if it does not parse
    match parse (← IO.FS.readFile file) with
    | .error e => IO.eprintln s!"yancore: not supported yet: {e}"; return 2
    | .ok m =>
      if m.typeOk && m.viewsOk && m.borrowOk then return 0
      let p := Prog.ofModule m
      let S := Shapes.ofModule m
      for f in m.fns do
        if !fnOk p S (gamma S f) f then IO.eprintln s!"ill-typed: fn `{f.name}`"
        if !f.mutOk p then IO.eprintln s!"error[E403]: `{f.name}` writes a variable that is not mutable"
      for (n, e) in m.viewErrors do IO.eprintln s!"error[E414]: `{n}` {e}"
      for (n, e) in m.borrowErrors do IO.eprintln s!"error[E402]: `{n}` {e}"
      return 1
  | ["clean", file] =>
    -- T2's premise (`Module.clean`): exit 0 if the module meets it, 1 if not, 2 if it does not
    -- parse
    match parse (← IO.FS.readFile file) with
    | .error e => IO.eprintln s!"yancore: not supported yet: {e}"; return 2
    | .ok m =>
      if m.clean then return 0
      let p := Prog.ofModule m
      let S := Shapes.ofModule m
      for f in m.fns do
        if !(f.clean p && (!f.copiesView p S m.stdSum || f.cleanStrict p)) then
          IO.eprintln s!"not clean: fn `{f.name}`{if f.copiesView p S m.stdSum then " (copies a view: the strict rule)" else ""}"
      return 1
  | _ => IO.eprintln usage; return 2
