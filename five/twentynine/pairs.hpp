#pragma once
// The choice of sign, the normal at the real vertex and all Y and X
// contacts must be consistent for a single vertex set.
struct JointNormals {
  using Bits = unsigned;
  struct Pair {
    Bits pick, conflict;
    bool allowY;
  };
  int d;
  Bits both = 0, start = 0;
  Bits side[2]{}, near[3]{};
  Pair pair[15]{};
  int count = 0;
  Bits bit(int g) const {
    ck(abs(g) <= d && !((g + d) % 2));
    return 1u << ((g + d) / 2);
  }
  JointNormals(const Family &family, const Region &v, Arc t)
      : d(family.B.back()) {
    ck(1 <= d && d <= 13);
    auto a = v.bounds(1, 0), b = v.bounds(0, 1);
    auto D = v.bounds(1, 1);
    I width = N / 2 - b.r - a.r;
    for (int g : family.B)
      both |= bit(g);
    Bits any = both;
    for (auto &q : family.options)
      for (int g : q.x)
        any |= bit(g);
    for (int g = -d; g <= d; g += 2) {
      Bits m = bit(g);
      if (!(m & any))
        continue;
      Arc r = t + g * D2;
      if (width > 0) {
        if (mod(r.l - b.r, N) + r.width() <= width)
          side[0] |= m;
        if (mod(r.l - b.r - N / 2, N) + r.width() <= width)
          side[1] |= m;
      }
      if (family.A.front() == 0) {
        if (r.forbidden(F))
          near[0] |= m;
        if ((r + a).forbidden(F))
          near[1] |= m;
        if ((r - b).forbidden(F))
          near[2] |= m;
      }
    }
    if (family.A.front() == 0 && a.r <= F)
      near[1] = near[0] = near[2];
    auto conflicts = [&](int j) {
      Bits out = 0;
      if (j > 0 && (b.r <= j * F || D.r <= (j + 1) * F)) {
        for (int g = -d; g <= d; g += 2) {
          Bits m = bit(g);
          if (!(m & any))
            continue;
          Arc r = t + g * D2;
          if ((r + a + j * D2).forbidden(F) || (r - b + (-j * D2)).forbidden(F))
            out |= m;
        }
      }
      return out;
    };
    for (int j : family.A)
      start |= conflicts(j);
    for (auto &q : family.options) {
      Bits m = 0;
      for (int g : q.x)
        m |= bit(g);
      ck(count < 15 && m);
      pair[count++] = {m, q.y ? conflicts(q.j) : 0u, q.y};
    }
  }
  // If a pair has lost every X choice, its Y contact is compulsory.
  // Once stable, choosing an available X for every other pair suffices.
  bool close(Bits excluded) const {
    Bits old;
    do {
      old = excluded;
      if (excluded & both)
        return false;
      for (int i = 0; i < count; ++i) {
        auto [pick, conflict, allowY] = pair[i];
        if (!(pick & ~excluded)) {
          if (!allowY)
            return false;
          excluded |= conflict;
        }
      }
    } while (excluded != old);
    return true;
  }
  bool possible() const {
    for (Bits m : side)
      for (Bits n : near)
        if (close(start | m | n))
          return true;
    return false;
  }
};
inline bool sameSet(const Family &f, const Region &v, Arc t) {
  return JointNormals(f, v, t).possible();
}
