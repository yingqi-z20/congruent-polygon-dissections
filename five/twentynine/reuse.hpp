// A failed proof holds throughout this parameter polytope.  Its disjunction
// is inherited by all descendants during this branch only.
vector<Why> learned;
struct Span {
  vector<Why> &v;
  size_t old;
  explicit Span(vector<Why> &a) : v(a), old(a.size()) {}
  ~Span() { v.resize(old); }
};
bool propagate(Poly &p) {
  for (int pass = 0; pass < 3; pass++) {
    size_t count = p.planes.size();
    for (auto it = learned.rbegin(); it != learned.rend(); ++it) {
      bool two = false;
      const Cut *left = nullptr;
      for (auto &k : it->v) {
        auto [a, b] = p.range(k);
        if (a <= 0) {
          if (left || b <= SLACK * W) {
            two = true;
            break;
          }
          left = &k;
        }
      }
      if (!two && (!left || !p.clip(*left)))
        return false;
    }
    if (count == p.planes.size())
      break;
  }
  return true;
}
vector<int> hitSamples;
void promote(int key) {
  if (key < 0)
    return;
  auto it = find(hitSamples.begin(), hitSamples.end(), key);
  if (it != hitSamples.end())
    hitSamples.erase(it);
  hitSamples.insert(hitSamples.begin(), key);
  if (hitSamples.size() > 9)
    hitSamples.resize(9);
}
