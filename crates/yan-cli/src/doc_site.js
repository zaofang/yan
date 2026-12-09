(() => {
  const q = document.getElementById("q");
  const hits = document.getElementById("hits");
  q.addEventListener("input", () => {
    const words = q.value.toLowerCase().split(/\s+/).filter(Boolean);
    hits.replaceChildren();
    if (!words.length) return;
    const found = YAN_INDEX.filter((e) => {
      const text = (e.name + " " + e.summary).toLowerCase();
      return words.every((w) => text.includes(w));
    }).slice(0, 20);
    for (const e of found) {
      // The generator supplies an encoded path relative to the current page.
      if (!e.url.startsWith("./")) continue;
      const li = document.createElement("li");
      const a = document.createElement("a");
      a.href = e.url;
      a.textContent = e.name;
      li.append(a, " ", e.kind, e.summary ? ": " + e.summary : "");
      hits.append(li);
    }
  });
})();
