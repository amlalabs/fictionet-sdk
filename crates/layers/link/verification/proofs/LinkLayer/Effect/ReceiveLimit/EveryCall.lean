import LinkLayer.Effect.ReceiveLimit.ConfigureAddress4
import LinkLayer.Effect.ReceiveLimit.ConfigureBroadcasts
import LinkLayer.Effect.ReceiveLimit.ConfigureRequest
import LinkLayer.Effect.ReceiveLimit.EgressResolving
import LinkLayer.Effect.ReceiveLimit.Seen
import LinkLayer.Top.WantRetry

/-! # Every call keeps the receive limit

`Link::new` and `Link::set_receive_limit` alone write it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s s' : lm.State} {now : U64} {request : fictionet_interface_packets.Frame U32}

theorem arrive_keeps {frame answer} (ran : lm.takes.arrive s now frame = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := by
  rcases Nat.lt_or_ge s.receive_limit.val frame.bytes.length with over | fits
  · obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := public_receive_over_limit over ran <;> rfl
  · exact (public_receive_fitting_of_run fits ran).2

theorem refused_keeps {why} (ran : lm.takes.refused s now why = ok s') : s'.receive_limit = s.receive_limit :=
  (unboundedReceive_refused (now := now) (why := why) ran).2

theorem pull_keeps {answer} (ran : lm.takes.pull s now = ok (answer, s')) : s'.receive_limit = s.receive_limit :=
  (unboundedReceive_pull ran).2

theorem advance_keeps (ran : Link.advance lm.mem s now = ok s') : s'.receive_limit = s.receive_limit := by
  rw [LinkEffect.advance_eq] at ran
  cases Library.ok_inj ran
  rfl

theorem header_keeps {answer} (ran : lm.layer.header s request = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := (unboundedReceive_header ran).2

theorem send_to_keeps {answer} (ran : Link.send_to lm.mem s request = ok (answer, s')) :
    s'.receive_limit = s.receive_limit :=
  let ⟨_, headed⟩ := LinkEffect.header_of_send_to lm.mem _ _ _ _ ran
  header_keeps headed

theorem wrap_keeps {out out' : Slice U8} (ran : lm.layer.wrap s now request out = ok (s', out')) :
    s'.receive_limit = s.receive_limit := (unboundedReceive_wrap ran).2

theorem wrap_resolved_keeps {mac : Std.Array U8 6#usize} {out out' : Slice U8}
    (ran : Link.wrap_resolved lm.mem s now request mac out = ok (s', out')) : s'.receive_limit = s.receive_limit := by
  have kept : KeptBy limitFst (fun s : lm.State => Link.wrap_resolved lm.mem s now request mac out) :=
    keptBy_of_free (call := fun s => Link.wrap_resolved lm.mem s now request mac out)
      (callN := fun s => wrapResolvedN lm.mem s now request mac out) (by intros; rfl) (by intros; rfl)
      (by rintro ⟨⟩ limit; exact wrapResolved_limit ..)
  exact (congrArg (·.1.receive_limit) (kept ran).2).symm

theorem want_keeps (ran : lm.layer.want s now request = ok s') : s'.receive_limit = s.receive_limit :=
  (unboundedReceive_want ran).2

theorem want_retry_keeps {answer} (ran : lm.layer.want_retry s now request = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := want_keeps (LinkLayerTop.want_of_want_retry lm.mem ran)

theorem resolving_v6_keeps {token} (ran : lm.layer.resolving_v6 s request = ok (token, s')) :
    s'.receive_limit = s.receive_limit := (unboundedReceive_resolving_v6 ran).2

theorem prepare_keeps {answer} (ran : lm.layer.prepare s now = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := (unboundedReceive_prepare ran).2

theorem emit_keeps {out out' : Slice U8} (ran : lm.layer.emit s now out = ok (s', out')) :
    s'.receive_limit = s.receive_limit := (unboundedReceive_emit ran).2

theorem unsent_keeps {why} (ran : lm.layer.unsent s now why = ok s') : s'.receive_limit = s.receive_limit :=
  (unboundedReceive_unsent (why := why) ran).2

theorem deferred_keeps (ran : lm.layer.deferred s now = ok s') : s'.receive_limit = s.receive_limit :=
  (unboundedReceive_deferred ran).2

theorem unblocked_keeps (ran : lm.layer.unblocked s = ok s') : s'.receive_limit = s.receive_limit :=
  (unboundedReceive_unblocked ran).2

theorem address4_keeps {asked} (ran : Link.address4 lm.mem s asked = ok s') : s'.receive_limit = s.receive_limit :=
  (unboundedReceive_address4 ran).2

theorem request_keeps {asked} (ran : discovery.Link.request lm.mem s now asked = ok s') :
    s'.receive_limit = s.receive_limit := (unboundedReceive_request ran).2

theorem set_ipv4_broadcasts_keeps {broadcasts : Slice U32}
    (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') : s'.receive_limit = s.receive_limit :=
  (unboundedReceive_set_ipv4_broadcasts ran).2

theorem learn_keeps {address : U32} {mac : Std.Array U8 6#usize} {insert heard merged}
    (ran : Link.learn lm.mem s address mac now insert heard = ok (merged, s')) :
    s'.receive_limit = s.receive_limit := (unbounded_receive_learn_neighbour core.num.Usize.MAX ran).2

private theorem confirm6_keeps {confirm} (ran : discovery.Link.confirm6 lm.mem s now confirm = ok s') :
    s'.receive_limit = s.receive_limit := by
  unfold discovery.Link.confirm6 at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases Library.ok_inj ran
    rfl
  · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have kept := unbounded_receive_apply_six core.num.Usize.MAX ran
    exact kept.2

theorem call_keeps {asked answer} (ran : Link.call lm.mem s now asked = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := by
  unfold Link.call at ran
  obtain ⟨told, advanced, ran⟩ := Library.bind_ok_inv ran
  refine Eq.trans ?_ (advance_keeps advanced)
  cases asked with
  | Address4 _ =>
    obtain ⟨_, run, ran⟩ := Library.bind_ok_inv ran
    exact (Library.ok_pair_inj ran).2 ▸ address4_keeps run
  | Address _ =>
    obtain ⟨_, run, ran⟩ := Library.bind_ok_inv ran
    exact (Library.ok_pair_inj ran).2 ▸ request_keeps run
  | Confirm _ =>
    obtain ⟨_, run, ran⟩ := Library.bind_ok_inv ran
    exact (Library.ok_pair_inj ran).2 ▸ confirm6_keeps run
  | Report _ =>
    obtain ⟨found, -, ran⟩ := Library.bind_ok_inv ran
    cases found <;> exact (Library.ok_pair_inj ran).2 ▸ rfl
  | Parameters =>
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    exact (Library.ok_pair_inj ran).2 ▸ rfl

end LinkReceiveLimit
