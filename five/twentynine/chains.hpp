// Use one family for each attainable (J,d,ell). For each vertex pair
// retain the disjunction of its possible complete Y and X contacts.
struct Choice {
  int j;
  vector<int> x;
  bool y;
};
struct Family {
  int ell;
  vector<int> A, B;
  vector<Choice> options;
  bool alone(int g) const {
    // A counterpart anywhere between the endpoints is left possible.
    int x = int(mod(-2 * ell - g, 58));
    int d = B.back();
    return min(x, 58 - x) > d;
  }
  bool ok(const Region &v, Arc t) const {
    Chain chain{ell, A, B};
    return chain.ok(v, t);
  }
};
inline vector<Family> chains(int J, int d) {
  vector<Family> out;
  int e = J % 2;
  if (J > 24 - 3 * e || d < 13 - J / 2 || d > 13)
    return out;
  for (int l = e + 2; l + 2 * d < 58 - e; l += 2) {
    Family f{l + d, {}, {}, {}};
    bool pass = true;
    for (int j = e; j <= 28 + e; j += 2) {
      vector<int> pick;
      bool endpoint = false;
      for (int g = -d; g <= d; g += 2) {
        if (dist0(f.ell + g) != j)
          continue;
        pick.push_back(g);
        if (abs(g) == d)
          endpoint = true;
      }
      if (j == e || j == J || pick.empty()) {
        if (endpoint || j > J) {
          pass = false;
          break;
        }
        f.A.push_back(j);
      } else if (endpoint) {
        for (int g : pick)
          if (abs(g) == d)
            f.B.push_back(g);
      } else if (j > J && pick.size() == 1) {
        f.B.push_back(pick.front());
      } else {
        f.options.push_back({j, pick, j < J});
      }
    }
    if (pass) {
      sort(f.B.begin(), f.B.end());
      ck(f.B.front() == -d && f.B.back() == d && f.A.front() == e &&
         f.A.back() == J);
      out.push_back(std::move(f));
    }
  }
  return out;
}
