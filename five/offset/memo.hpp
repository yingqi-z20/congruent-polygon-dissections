// Included inside Mesh. Only suggests paths, like raw grid search.
struct Memo {
  Word key;
  bool ok;
  Step result;
};
vector<Memo> cache;
// Each key consists of three 2-bit membership values, twelve 2-bit
// edge masks and three 6-bit edge masks.
Word tag(int i, int d) const {
  auto &x = cells[i];
  Word z = Word(x.p[0]) | (Word(x.p[1]) << 2) | (Word(x.p[2]) << 4);
  if (!d)
    return z | (((Word(1) << 42) - 1) << 6);
  const auto &a = layer[d - 1];
  for (int j = 0; j < 12; j++)
    z |= Word(a[x.child[j]].out[j]) << (6 + 2 * j);
  for (int j = 12; j < 15; j++)
    z |= Word(a[x.child[j]].out[j]) << (30 + 6 * (j - 12));
  return z;
}
bool lookup(int i, int d, Step &step) {
  Word key = tag(i, d);
  auto &m = cache[(key * Word(0x9e3779b97f4a7c15ULL)) >> 50];
  if (m.key != key + 1) {
    m.key = key + 1;
    Mask v = base(i, -1, d);
    m.ok = t.local(v) != 0;
    if (m.ok)
      for (int j = 0; j < 15; j++) {
        int back = Tree::flip(j);
        int x = v.a[back];
        v.a[back] = Tree::full(back);
        m.result.out[j] = t.infer(v, back);
        v.a[back] = x;
      }
  }
  if (m.ok)
    step = m.result;
  return m.ok;
}
