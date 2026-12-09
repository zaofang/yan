import YanCore.VKeep

/-! # The relaxed borrow rule generalises the strict one (#3074)

Up to #3043, `Block.clean` kept a view's source for the rest of the block: no later statement
wrote the view or what it views, and no join point of the block wrote either. #3074 keeps the
source only while the view is still to be read (`Block.vsrcOk`). The strict rule is kept here as
`Module.cleanStrict`, and `Module.clean_of_strict` shows every module it accepts is clean, so T2
holds on every module it held on before. -/

namespace YanCore

/-- No join point of the block writes a variable of a view the block makes. -/
def Block.jpsKeepStrict (p : Prog) (b : Block) : Bool :=
  (vnames (Block.vlets p b)).all fun x => jpsNoWrite x (blockJps b)

mutual
def Stmt.cleanStrict (p : Prog) (io : List (Option String)) : Stmt → Bool
  | .let_ _ pat _ r => r.clean p && vletOk p pat r
  | .assign _ r | .assert r | .rhs r => r.clean p
  | .if_ _ t e => Block.cleanStrict p io t && Block.cleanStrict p io e && Block.jpsKeepStrict p t &&
      Block.jpsKeepStrict p e
  | .match_ _ arms => Stmt.cleanArmsStrict p io arms
  | .loop _ b => Block.cleanStrict p io b && (Block.vlets p b).isEmpty
  | .jp _ ps b => ps.all (fun q => !p.nul q.1) && Block.cleanStrict p io b && (Block.vlets p b).isEmpty
  | .become c => !c.viaVar && c.clean p && c.args.all (Arg.clean p) && c.args.map Arg.inoutVar? == io
  | .par bs => Stmt.cleanBranchesStrict p io bs && (Stmt.vletsBranches p bs).isEmpty
  | _ => true

/-- Once a statement makes a view, no later statement of the block writes the view or what it
views. -/
def Block.cleanStrict (p : Prog) (io : List (Option String)) : Block → Bool
  | [] => true
  | s :: ss => Stmt.cleanStrict p io s && Block.cleanStrict p io ss &&
      (vnames (Stmt.vlets p s)).all fun x => Block.noWrite x ss

def Stmt.cleanArmsStrict (p : Prog) (io : List (Option String)) : List (Pat × Block) → Bool
  | [] => true
  | (_, b) :: rest => Block.cleanStrict p io b && Block.jpsKeepStrict p b && Stmt.cleanArmsStrict p io rest

def Stmt.cleanBranchesStrict (p : Prog) (io : List (Option String)) : List Block → Bool
  | [] => true
  | b :: bs => Block.cleanStrict p io b && Stmt.cleanBranchesStrict p io bs
end

def Fn.viewsCleanStrict (p : Prog) (f : Fn) : Bool :=
  Block.jpsKeepStrict p f.body && (Block.vlets p f.body).all (fun xy => f.params.all (·.name != xy.1)) &&
    (vnames (Block.vlets p f.body)).all (fun x => f.ensures.all (Rhs.noWrite x)) &&
    f.params.all fun q => !f.borrows q || f.keeps q.name

def Fn.cleanStrict (p : Prog) (f : Fn) : Bool :=
  f.params.all (fun q => !p.nul q.name) && decide (f.params.map (·.name)).Nodup && !p.nul "out" &&
    f.requires.all (Rhs.clean p) && f.ensures.all (Rhs.clean p) && Block.cleanStrict p f.inouts f.body &&
    f.viewsCleanStrict p

/-- The rule up to #3043. -/
def Module.cleanStrict (m : Module) : Bool := m.fns.all (·.cleanStrict (Prog.ofModule m))

end YanCore

namespace YanCore.Ref

theorem all_vkeys {l : List (String × String)} {P : String → Bool} (h : (vnames l).all P = true) :
    (vkeys l).all P = true :=
  List.all_eq_true.2 fun x hx => List.all_eq_true.1 h x (vkeys_vnames hx)

theorem jpsKeep_of_strict (h : Block.jpsKeepStrict p b = true) : Block.jpsKeep p b = true := all_vkeys h

mutual
theorem stmt_clean_of_strict : ∀ s : Stmt, Stmt.cleanStrict p io s = true → Stmt.clean p io s = true
  | .let_ .., h | .assign .., h | .assert _, h | .rhs _, h | .become _, h => by
    simpa only [Stmt.cleanStrict, Stmt.clean] using h
  | .if_ a t e, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨block_clean_of_strict t h.1.1.1, block_clean_of_strict e h.1.1.2⟩, jpsKeep_of_strict h.1.2⟩,
      jpsKeep_of_strict h.2⟩
  | .match_ a arms, h => by
    simp only [Stmt.cleanStrict, Stmt.clean] at h ⊢; exact arms_clean_of_strict arms h
  | .loop l b, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨block_clean_of_strict b h.1, h.2⟩
  | .jp k ps b, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, block_clean_of_strict b h.1.2⟩, h.2⟩
  | .par bs, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨branches_clean_of_strict bs h.1, h.2⟩
  | .break_ .., _ | .continue_ _, _ | .jump .., _ | .ret _, _ | .fail _, _ | .unreachable, _ => by
    simp only [Stmt.clean]

theorem block_clean_of_strict : ∀ b : Block, Block.cleanStrict p io b = true → Block.clean p io b = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Block.cleanStrict, Block.clean, Bool.and_eq_true] at h ⊢
    exact ⟨⟨stmt_clean_of_strict s h.1.1, block_clean_of_strict ss h.1.2⟩, all_vkeys h.2⟩

theorem arms_clean_of_strict : ∀ arms : List (Pat × Block),
    Stmt.cleanArmsStrict p io arms = true → Stmt.cleanArms p io arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [Stmt.cleanArmsStrict, Stmt.cleanArms, Bool.and_eq_true] at h ⊢
    exact ⟨⟨block_clean_of_strict b h.1.1, jpsKeep_of_strict h.1.2⟩, arms_clean_of_strict rest h.2⟩

theorem branches_clean_of_strict : ∀ bs : List Block,
    Stmt.cleanBranchesStrict p io bs = true → Stmt.cleanBranches p io bs = true
  | [], _ => rfl
  | b :: bs, h => by
    simp only [Stmt.cleanBranchesStrict, Stmt.cleanBranches, Bool.and_eq_true] at h ⊢
    exact ⟨block_clean_of_strict b h.1, branches_clean_of_strict bs h.2⟩
end

mutual
/-- Under the strict rule a view's source is kept for the rest of its block and by the block's
join points, so it is kept while the view is still to be read. -/
theorem stmt_vsrcOk_of_strict : ∀ (s : Stmt) {later : List String},
    Stmt.cleanStrict p io s = true → Stmt.vsrcOk p later s = true
  | .if_ a t e, later, h => by
    simp only [Stmt.cleanStrict, Bool.and_eq_true] at h
    simp only [Stmt.vsrcOk, Bool.and_eq_true]
    exact ⟨block_vsrcOk_of_strict t h.1.1.1 (List.all_eq_true.1 h.1.2),
      block_vsrcOk_of_strict e h.1.1.2 (List.all_eq_true.1 h.2)⟩
  | .match_ a arms, later, h => by
    simp only [Stmt.cleanStrict] at h; simp only [Stmt.vsrcOk]; exact arms_vsrcOk_of_strict arms h
  | .let_ .., _, _ | .assign .., _, _ | .loop .., _, _ | .break_ .., _, _ | .continue_ .., _, _
  | .jp .., _, _ | .jump .., _, _ | .ret .., _, _ | .fail .., _, _ | .become .., _, _
  | .par .., _, _ | .assert .., _, _ | .unreachable, _, _ | .rhs .., _, _ => by simp only [Stmt.vsrcOk]

theorem block_vsrcOk_of_strict : ∀ (b : Block) {later : List String} {jps : List (String × (List String × Block))},
    Block.cleanStrict p io b = true → (∀ x ∈ vnames (Block.vlets p b), jpsNoWrite x jps = true) →
    Block.vsrcOk p later jps b = true
  | [], _, _, _, _ => rfl
  | s :: ss, later, jps, h, hj => by
    simp only [Block.cleanStrict, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Block.vsrcOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨stmt_vsrcOk_of_strict s h.1.1, block_vsrcOk_of_strict ss h.1.2 fun x hx => hj x ?_⟩,
      fun x _ u hu => ⟨vkeeps_of_noWrite ss (h.2 u hu), .inr (hj u ?_)⟩⟩
    · simp only [Block.vlets, vnames_append, List.mem_append]; exact .inr hx
    · simp only [Block.vlets, vnames_append, List.mem_append]; exact .inl hu

theorem arms_vsrcOk_of_strict : ∀ (arms : List (Pat × Block)) {later : List String},
    Stmt.cleanArmsStrict p io arms = true → Stmt.vsrcOkArms p later arms = true
  | [], _, _ => rfl
  | (_, b) :: rest, later, h => by
    simp only [Stmt.cleanArmsStrict, Bool.and_eq_true] at h
    simp only [Stmt.vsrcOkArms, Bool.and_eq_true]
    exact ⟨block_vsrcOk_of_strict b h.1.1 (List.all_eq_true.1 h.1.2), arms_vsrcOk_of_strict rest h.2⟩
end

theorem Fn.clean_of_strict {f : Fn} (h : f.cleanStrict p = true) : f.clean p = true := by
  simp only [Fn.cleanStrict, Fn.viewsCleanStrict, Bool.and_eq_true] at h
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true]
  exact ⟨⟨⟨h.1.1, block_clean_of_strict _ h.1.2⟩, ⟨⟨⟨jpsKeep_of_strict h.2.1.1.1, h.2.1.1.2⟩, h.2.1.2⟩, h.2.2⟩⟩,
    block_vsrcOk_of_strict _ h.1.2 (List.all_eq_true.1 h.2.1.1.1)⟩

/-- The relaxed rule is a strict generalisation: every module the rule up to #3043 accepted is
clean, so T2 and `t2_equiv` hold on it. -/
theorem Module.clean_of_strict {m : Module} (h : m.cleanStrict = true) : m.clean = true := by
  simp only [Module.cleanStrict, Module.clean, List.all_eq_true] at h ⊢
  exact fun f hf => Fn.clean_of_strict (h f hf)

end YanCore.Ref
