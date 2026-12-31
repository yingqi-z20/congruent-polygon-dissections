// The coordinates of all tests are relative to a single midpoint ell.
// As with boundary probes, every failed alternative contributes to e.
bool optionalContact(int opt) {
  ck(M.forms.size() == 1);
  const auto &form = M.forms.front();
  const auto &q = form.options.at(opt);
  if (q.y && h.tryPoint(Y(q.j), true, false, q.j))
    return false;
  for (int g : q.x) {
    bool full = h.G <= N / 2 && M.d + abs(g) >= 10 && M.complete(g, h.G);
    if (h.tryPoint(X(g), true, full))
      return false;
  }
  return true;
}
