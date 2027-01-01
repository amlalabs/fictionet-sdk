import FictionetEngineDnsCounted.zones_same_label
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # The work of comparing two labels

One turn an octet, which folds the case of both octets. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_domain_names.Counted

theorem case_equal_loop_rounds_le (left right : Slice U8) (position : Usize) :
    Bounded (case_equal_loop left right position) ((left.length - position.val + 1) * case_equal_loop.body.cost) := by
  refine Bounded.loop (fun at_ : Usize => left.length - at_.val) (fun _ => case_equal_loop.body.bounded ..) (fun at_ next c run => ?_) position
  rw [case_equal_loop.body] at run
  run_walk run
  all_goals first
    | (cases (run_pure_value_ok run).1; done)
    | (obtain ⟨⟨⟩, -⟩ := run_pure_value_ok run; bound_saturate; scalar_tac)

end fictionet_proto_domain_names.Counted

namespace fictionet_engine_dns.Counted

theorem zones.same_label.work (x : Slice U8) (here : Usize) (y : Slice U8) (there : Usize) {tag : U8}
    (read : Slice.index_usize x here = ok tag) : Bounded (zones.same_label x here y there) (3 * tag.val + 5) := by
  have wide : Std.lift (UScalar.cast .Usize tag) = ok (UScalar.cast .Usize tag) := rfl
  have := fictionet_proto_domain_names.Counted.case_equal_loop_rounds_le
  have cost : fictionet_proto_domain_names.Counted.case_equal_loop.body.cost = 3 := rfl
  unfold zones.same_label fictionet_proto_domain_names.Counted.case_equal
  bound_done

end fictionet_engine_dns.Counted
