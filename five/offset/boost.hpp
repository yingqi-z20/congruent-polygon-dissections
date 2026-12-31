// Included inside Solver. The nearby parameter p and the floating mesh
// only suggest a tree. A box b is discharged here only via add == 2,
// which checks every integer inequality on b by Cert::covers.
I boostAt = 1800;
bool goDeeper(const Box &b, I w, bool final) {
  Box p = b;
  I angle = (p.m[4] * 3 * n + H / 2) / H;
  I a = (angle * H + 3 * n / 2) / (3 * n);
  auto &m = p.m;
  if (!final) {
    if (abs(m[4] - a) > H / 1200)
      return false;
    if (angle % 3 == 0) {
      if (abs(m[2]) > H / 280)
        return false;
      m[2] = 0;
      if (abs(m[0] + m[1] + m[3]) < H / 240)
        m[3] = -m[0] - m[1];
    } else {
      if (abs(m[0] + 2 * m[1]) > H / 140 || abs(7 * m[0] - 8 * m[2]) > H / 45)
        return false;
      m[1] = -m[0] / 2;
      m[2] = m[0] * 8660254 / 10000000;
    }
    m[4] = a;
    p.r = {400, 400, 400, 400, 100};
    if (recentFits(p)) {
      boostAt = leaves + 200;
      return false;
    }
  }
  I oldhit = hit;
  boostAt = leaves + 2700;
  g.set(p);
  tree.setup();
  const Tab &tab = table(p.m[4]);
  Box probe = p;
  if (!final)
    probe.r = {70, 70, 70, 70, 17};
  I best = 0;
  Cert winner;
  int level = 0;
  for (int N : {80, 140, 200, 280, 400, 520, 640, 800}) {
    if (!final && N > 520)
      break;
    Mesh u(tree);
    int count = 0;
    u.go(N, DEG, .80 / N, 550, [&](Seed seed, int dep) {
      visits[dep]++;
      Cert q = tree.check(tab, seed, tree.obs);
      if (!q.covers(probe))
        return false;
      I lo = 0, hi = H / 30;
      while (lo + 1 < hi) {
        I x = (lo + hi) / 2;
        Box z = p;
        z.r = {x, x, x, x, x / 4};
        if (q.covers(z))
          lo = x;
        else
          hi = x;
      }
      if (lo > best || !level) {
        best = lo;
        winner = std::move(q);
        level = dep;
      }
      return best > max(8 * w, H / 320) || ++count >= 24;
    });
    if (level && (best > 600 || final))
      break;
  }
  if (!level) {
    boostAt = leaves + 5200;
    return false;
  }
  int value = add(std::move(winner), b, probe, level);
  ck(value && hit == oldhit + 1);
  return value == 2;
}
