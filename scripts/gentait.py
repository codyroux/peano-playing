"""Print the Lean text of `cn_intro` and `tait` (pasted into PeanoPlaying/PfTait.lean)."""
from sproof import theorem

KV = "K n ap fs sn cl sb wh".split()
out = []
t = theorem("cn_intro", "Introduction of `CodeNormAt`.", KV + ["t", "c", "f"],
            "FixK K →ₕ KIs K n ap fs sn cl sb wh →ₕ NumCode (pv c) (pv t) →ₕ OpenClosed (pv n) (pv t) (pv f) →ₕ "
            "CodeNormAtD c f",
            [("ex", KV + ["t"]), ("lean", "repeat' apply Proves.andI\nall_goals ha_hyp")])
out.append(t.replace("s_simp; ha_intros", "r_simp; ha_intros", 1))
t = theorem("tait", "**Formalized Tait**: HA proves that every typed term has a coded proof of\n"
            "its normalization. From `bundle` and `tait_core` (`fund` at the empty context and type\n"
            "`nat`, with `Closed(c̄)` from `sh_gen`).", ["c"],
            "TypedD c →ₕ ∃ₕ f, CodeNormAtD c f ∧ₕ PrD f",
            [("have", "bundle"), ("open", KV),
             ("use", "tait_core", KV), ("ihk", 0, ["c"]), ("open", ["f", "t"]),
             ("use", "cn_intro", KV + ["t", "c", "f"]),
             ("ex", ["f"]), ("lean", "apply Proves.andI\n· ha_hyp\n· ha_hyp")],
            heartbeats=50000000)
out.append(t.replace("s_simp; ha_intros", "r_simp; ha_intros", 1))
open("tait_out.lean", "w", encoding="utf-8").write("\n".join(out))
print("ok")
