"""Generate the unchanged local inference rules with normalized geometry."""

from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "h3"


def create(d):
    s = (BASE / "search.hpp").read_text()
    core = s[
        s.index(" template<bool T> bool noEdge") : s.index(
            " template<bool T> bool find"
        )
    ]
    old = "Q z={e<6?r[j]*q.z+a:r[j^1]*(q.z-a),q.d-1,K(0)};"
    assert core.count(old) == 1
    core = core.replace(
        old,
        """int step=e<6?j:(j^1);
   Q z={e<6?r[j]*q.z+a:r[j^1]*(q.z-a),q.d-1,K(0),r[step]*q.b,q.i+(step?-1:1)};""",
    )
    (d / "search.inc").write_text(core)
    src = (BASE / "exact.hpp").read_text()
    loc = src[src.index("struct Local{") : src.index("struct Box{")]
    loc = loc.replace("struct Local{", "struct Root{")
    loc = loc.replace("const vector<Obs>& obs", "const vector<Obs>& obs, int forced")
    loc = loc.replace(
        "tree[0]=Data{};", "tree[0]=Data{}; if(forced>=0)tree[0].req[0]=2;"
    )
    loc = loc.replace(
        "if(!i)return !d.can(0)&&!d.can(1);",
        "if(!i)return forced>=0?!d.can(forced):!d.can(0)&&!d.can(1);",
    )
    assert loc.count("forced") == 4
    (d / "root.inc").write_text(loc)


if __name__ == "__main__":
    import sys

    dest = Path(sys.argv[1])
    dest.mkdir(exist_ok=True, parents=True)
    create(dest)
