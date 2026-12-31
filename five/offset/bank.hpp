#pragma once
#include <fstream>
#include <sstream>
#include <string>

// Precomputed proposals are ordinary spatial tree certificates. No cached
// decision or radius is read from the file. The checks use the current polygon
// and the current parity, with a common angular Taylor center per record.
struct Bank {
  vector<Cert> proofs;
  void read(const char *name, int n, int beta, const Rules &rules, int index,
            int parts) {
    ck(parts > 0 && parts <= H / 2 && 0 <= index && index < parts);
    ifstream input(name);
    ck(input.good());
    string row;
    unique_ptr<Tab> anchor;
    while (getline(input, row)) {
      istringstream in(row);
      int sides, parity, count;
      I a, x, y;
      ck(bool(in >> sides >> parity >> a >> x >> y >> count));
      ck(n == sides && (parity == 0 || parity == 1));
      if (beta != parity)
        continue;
      ck(0 <= a && a <= H && -3 * H <= x && x <= 3 * H && -3 * H <= y &&
         y <= 3 * H);
#ifdef OFFSET_LOCAL
      // Select only proposals whose Taylor center is in this band.
      if (a * parts < index * H || a * parts > (index + 1) * H)
        continue;
#endif
      ck(count > 0 && count <= 3000);
      vector<Rules::Obs> obs(count);
      for (auto &z : obs) {
        ck(bool(in >> z.w >> z.k >> z.p >> z.l));
        ck(z.w < (Word(1) << (4 * DEG)) && z.l >= 0 && z.l < n);
      }
      in >> ws;
      ck(in.eof());
      if (!anchor || a != anchor->a)
        anchor.reset(new Tab(n, a));
      proofs.push_back(rules.check(*anchor, {-1, x, y}, obs));
    }
    ck(input.eof() && !proofs.empty());
  }
  bool covers(const Box &b) {
    for (auto &a : proofs)
      if (a.covers(b)) {
        swap(a, proofs.front());
        return true;
      }
    return false;
  }
};
