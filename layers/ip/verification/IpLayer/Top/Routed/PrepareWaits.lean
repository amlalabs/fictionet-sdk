import IpLayer.Top.Routed.Expire
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.WakeAfterCalls

/-! # What IP waits for after `prepare`, on a host with any static routes

`RoutedAt.prepare_waits`: after `prepare`, whatever it answered, `WaitsAfter` holds, and an answer is a message
owed that no retry holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerExpire Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- The host `host` inside a `prepare` at `now` from the state `s`, which asks for a wake at `want` and draws its
identifications again at `draw`. -/
private structure Inside (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now want draw : U64) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Prop where
  at_ : ∃ st, RoutedAt mem c₀ h { s with host } st
  clock : max (callNow now).val host.now.val = max (callNow now).val s.host.now.val
  want : host.want_wake = want
  draw : host.ident4_wake = draw
  /-- A host with static routes brings its clock to the call first. -/
  clocked : (h.routes4 = [] ∧ h.routes6 = []) ∨ (callNow now).val ≤ host.now.val

private theorem RoutedAt.no_routes_iff {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st) :
    IpEffect.NoRoutes s.host ↔ h.routes4 = [] ∧ h.routes6 = [] := by
  obtain ⟨rows4, _, most4, take4⟩ := at_.inv.routes4Take
  obtain ⟨rows6, _, most6, take6⟩ := at_.inv.routes6Take
  have length4 := congrArg List.length take4
  have length6 := congrArg List.length take6
  rw [List.length_take] at length4 length6
  unfold IpEffect.NoRoutes
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> scalar_tac

/-- No static route ends between the host's clock and the call's. -/
private theorem RoutedAt.routes_later {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (ticked : (h.routes4 = [] ∧ h.routes6 = []) ∨ (callNow now).val ≤ s.host.now.val)
    (early : max (callNow now).val s.host.now.val < U64.max - 1) :
    IpEffect.RoutesReadable mem s.host ∧ max (callNow now).val s.host.now.val < IpEffect.routeEnd mem s.host := by
  obtain ⟨_, read4, _⟩ := at_.inv.routes4Take
  obtain ⟨_, read6, _⟩ := at_.inv.routes6Take
  refine ⟨.inr ⟨⟨_, read4⟩, _, read6⟩, ?_⟩
  rcases ticked with none_ | ticked
  · rw [IpEffect.routeEnd_none mem (at_.no_routes_iff.mpr none_)]; omega
  · have := IpEffect.routeEnd_later mem s.host; omega

private theorem callNow_callNow : (callNow (callNow now)).val = (callNow now).val := by
  rw [callNow_val, callNow_val]; omega

private theorem Inside.ticked {want draw eff : U64} {host next : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (inside : Inside mem c₀ h s now want draw host) (run : Host.tick mem host (callNow now) = ok (eff, next)) :
    Inside mem c₀ h s now want draw next := by
  obtain ⟨⟨_, at_⟩, clock, rfl, rfl, ticked⟩ := inside
  obtain ⟨at_, rfl, value⟩ := at_.ticked run
  rw [callNow_callNow] at value
  exact ⟨⟨_, at_⟩, by dsimp only at value ⊢; omega, rfl, rfl,
    ticked.imp id fun _ => by dsimp only; omega⟩

/-- The deadline for the identifications, cleared when it has come. -/
private theorem Inside.redrawn {want draw : U64} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (inside : Inside mem c₀ h s now want draw host) :
    Inside mem c₀ h s now want 0#u64 { host with ident4_wake := 0#u64 } := by
  obtain ⟨⟨st, at_⟩, clock, want, _, ticked⟩ := inside
  exact ⟨⟨_, at_.with_host (left := st.q.owed) (routedInv_frame at_.inv [.ident4Wake] [] (by ip_frame_same)
    (by ip_frame_same) (by
      routed_frame_rest
      case ident4Deadline => exact Nat.zero_le _)) rfl⟩, clock, want, rfl, ticked⟩

/-- **After `prepare`**, whatever it answered, each time IP waits for is after the clock, and an answer is a
message owed that no retry holds. -/
theorem RoutedAt.prepare_waits {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (early : max (callNow now).val s.host.now.val < U64.max - 1)
    {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s')) :
    ∃ q, WaitsAfter mem s' q now ∧ (o ≠ none → s'.retry = none ∧ q.owed ≠ []) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  rw [call_time_eq, bind_ok] at run
  obtain ⟨want, woken, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, both, run⟩ := Library.bind_ok_inv run
  obtain ⟨h0, timed, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, drawn, run⟩ := Library.bind_ok_inv run
  obtain ⟨h2, aged, run⟩ := Library.bind_ok_inv run
  obtain ⟨h3, settled, run⟩ := Library.bind_ok_inv run
  obtain ⟨s1, expired, run⟩ := Library.bind_ok_inv run
  obtain ⟨front, read, run⟩ := Library.bind_ok_inv run
  -- The wake asked for.
  have later : max (callNow now).val s.host.now.val < want.val := by
    obtain ⟨_, post⟩ := prepare_want_wake_spec s.host.want_wake (callNow now) s.host.now
    cases Library.ok_inj (post.run.symm.trans woken)
    exact post.after_now early
  have asked : RoutedAt mem c₀ h { s with host := { s.host with want_wake := want } } st :=
    at_.with_host (left := st.q.owed) (routedInv_frame at_.inv [.wantWake] [] (by ip_frame_same)
      (by ip_frame_same) (by routed_frame_rest)) rfl
  -- The clock, with static routes.
  have in0 : Inside mem c₀ h s now want s.host.ident4_wake h0 := by
    split at timed
    · have value := set_now_now_val mem _ _ _ timed
      rw [callNow_callNow] at value
      have at_ := asked.set_now timed
      rw [set_now_route_cache_eq] at timed
      cases Library.ok_inj timed
      exact ⟨⟨_, at_⟩, by dsimp only at value ⊢; omega, rfl, rfl, .inr (by dsimp only at value ⊢; omega)⟩
    · rename_i none_
      cases Library.ok_inj timed
      cases Library.ok_inj both
      exact ⟨⟨_, asked⟩, rfl, rfl, rfl,
        .inl (asked.no_routes_iff.mp ((IpEffect.no_routes_iff _).mp (by simpa only [bne_iff_ne, ne_eq, not_not] using none_)))⟩
  -- The deadline for the identifications.
  obtain ⟨draw, h1, drawLater, in1, aged⟩ : ∃ draw h1,
      max (callNow now).val s.host.now.val < IpEffect.identificationWake draw ∧
        Inside mem c₀ h s now want draw h1 ∧ Host.path_mtu_clock mem h1 (callNow now) = ok h2 := by
    have never : max (callNow now).val s.host.now.val < IpEffect.identificationWake 0#u64 := by
      simp only [IpEffect.identificationWake]
      exact lt_of_lt_of_le early (Nat.sub_le _ _)
    split at drawn
    · split at drawn
      · obtain ⟨⟨_, _⟩, tick, drawn⟩ := Library.bind_ok_inv drawn
        cases Library.ok_inj drawn
        exact ⟨_, _, never, (in0.ticked tick).redrawn, aged⟩
      · split at drawn
        · obtain ⟨⟨_, _⟩, tick, drawn⟩ := Library.bind_ok_inv drawn
          cases Library.ok_inj drawn
          exact ⟨_, _, never, (in0.ticked tick).redrawn, aged⟩
        · rename_i call clock
          cases Library.ok_inj drawn
          refine ⟨_, h0, ?_, in0, aged⟩
          have call : ¬ h0.ident4_wake.val ≤ (callNow now).val := call
          have clock : ¬ h0.ident4_wake.val ≤ h0.now.val := clock
          have := in0.clock
          rw [← in0.draw, IpEffect.identificationWake, ite_eq_right (by omega)]
          omega
    · rename_i zero
      cases Library.ok_inj drawn
      refine ⟨_, h0, ?_, in0, aged⟩
      rw [← in0.draw, show h0.ident4_wake = 0#u64 by simpa only [bne_iff_ne, ne_eq, not_not] using zero]
      exact never
  have in2 : Inside mem c₀ h s now want draw h2 := by
    rw [IpLayerPmtu.path_mtu_clock_eq] at aged
    split at aged
    · obtain ⟨⟨_, _⟩, tick, aged⟩ := Library.bind_ok_inv aged
      cases Library.ok_inj aged
      exact in1.ticked tick
    · cases Library.ok_inj aged; exact in1
  -- The messages that no longer fit their paths.
  obtain ⟨⟨st3, at3⟩, clock3, want3, draw3, ticked3⟩ : Inside mem c₀ h s now want draw h3 := by
    split at settled
    · obtain ⟨⟨_, at_⟩, clock, want, draw, ticked⟩ := in2
      obtain ⟨_, at_, wantSame, drawSame, from_, upTo⟩ := at_.settle_owed settled
      rw [callNow_callNow] at upTo
      exact ⟨⟨_, at_⟩, by dsimp only at from_ upTo; omega, wantSame.trans want, drawSame.trans draw,
        ticked.imp id (·.trans from_)⟩
    · cases Library.ok_inj settled; exact in2
  -- The reassemblies whose time has come.
  obtain ⟨q, owes, clock1, want1, draw1, earliest, ⟨readable, routes⟩, held⟩ : ∃ q : Whole.State, Owes mem s1.host.icmp q.owed ∧
      max (callNow now).val s1.host.now.val = max (callNow now).val s.host.now.val ∧ s1.host.want_wake = want ∧
      s1.host.ident4_wake = draw ∧ max (callNow now).val s.host.now.val < s1.reasm.earliest.val ∧
      (IpEffect.RoutesReadable mem s1.host ∧ max (callNow now).val s1.host.now.val < IpEffect.routeEnd mem s1.host) ∧
      s1.retry = s.retry := by
    split at expired
    · obtain ⟨eff, picked, expired⟩ := Library.bind_ok_inv expired
      obtain ⟨_, wake, expired⟩ := Library.bind_ok_inv expired
      cases Library.ok_inj wake
      have value := later_clock_val picked
      split at expired
      · have same : callNow eff = eff := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
        obtain ⟨_, _, st', ran, post⟩ := expire_routed at3 eff (by rw [same]; dsimp only; omega)
        cases Library.ok_inj (ran.symm.trans expired)
        rw [same] at post
        obtain ⟨clock1, clocked⟩ : max (callNow now).val s1.host.now.val = max (callNow now).val s.host.now.val ∧
            ((h.routes4 = [] ∧ h.routes6 = []) ∨ (callNow now).val ≤ s1.host.now.val) := by
          obtain ⟨_, rfl⟩ | ⟨_, clock⟩ := post.idle
          · exact ⟨clock3, ticked3⟩
          · rw [clock]; omega
        refine ⟨st'.q, post.at_.inv.owed, clock1, by rw [post.host]; exact want3, by rw [post.host]; exact draw3,
          by have := post.earliest (by omega); omega,
          post.at_.routes_later clocked (by omega), post.deferral.2⟩
      · rename_i due
        have due : ¬ s.reasm.earliest.val ≤ eff.val := due
        cases Library.ok_inj expired
        exact ⟨st3.q, at3.inv.owed, clock3, want3, draw3, by dsimp only; omega, at3.routes_later ticked3 (by dsimp only; omega), rfl⟩
    · rename_i none_
      cases Library.ok_inj expired
      refine ⟨st3.q, at3.inv.owed, clock3, want3, draw3, ?_, at3.routes_later ticked3 (by dsimp only; omega), rfl⟩
      have none_ : s.reasm.earliest = core.num.U64.MAX := by simpa only [bne_iff_ne, ne_eq, not_not] using none_
      have most : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      dsimp only
      rw [none_, most]
      omega
  -- The answer.
  have waits {next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (host : next.host = s1.host) (reasm : next.reasm = s1.reasm)
      (retry : ∀ unit hop retry, front = some unit → next.retry = some (hop, retry) →
        addrOf hop = addrOf unit.requested.next_hop ∧ RetryPending next now retry) : WaitsAfter mem next q now := {
    owes := host ▸ owes
    want := by rw [host, clock1, want1]; exact later
    reassembly := by rw [host, reasm, clock1]; exact earliest
    identification := by rw [host, clock1, draw1]; exact drawLater
    readable := host ▸ readable
    routes := host ▸ routes
    retry := fun unit hop retry_ first => retry unit hop retry_ (Library.ok_inj (read.symm.trans (host ▸ first))) }
  cases front with
  | none => cases Library.ok_inj run; exact ⟨q, waits rfl rfl nofun, fun some_ => (some_ rfl).elim⟩
  | some unit =>
    have some_ : q.owed ≠ [] := fun nil => by
      obtain ⟨_, first, empty, _⟩ := front_spec mem _ _ owes
      cases (Library.ok_inj (read.symm.trans first)).trans (empty nil)
    obtain ⟨eff, clock, run⟩ := Library.bind_ok_inv run
    have value : eff.val = max (callNow now).val s1.host.now.val := by
      rw [← Library.ok_inj clock, core.cmp.impls.OrdU64.max_val]
    cases kept : s1.retry with
    | none =>
      simp only [kept] at run
      split at run <;> cases Library.ok_inj run <;>
        exact ⟨q, waits rfl rfl fun _ _ _ _ held => (by rw [kept] at held; cases held), fun _ => ⟨kept, some_⟩⟩
    | some waiting =>
      obtain ⟨hop, retry⟩ := waiting
      simp only [kept, Std.uncurry_apply_pair, IpLayerDropTo.same_hop_spec, bind_ok, decide_eq_true_eq,
        IpEffect.ip_unblocked_effect] at run
      have offered := waits (next := { s1 with deferred_at := core.num.U64.MAX, retry := none }) rfl rfl nofun
      have waiting (same : addrOf hop = addrOf unit.requested.next_hop) (pending : RetryPending s1 now retry) :
          WaitsAfter mem s1 q now := waits rfl rfl fun _ _ _ first held => by
        cases first
        cases kept.symm.trans held
        exact ⟨same, pending⟩
      split at run
      · rename_i same
        cases retry with
        | At target =>
          dsimp only at run
          split at run
          · cases Library.ok_inj run
            exact ⟨q, offered, fun _ => ⟨rfl, some_⟩⟩
          · rename_i ahead
            have pending : max _ _ < target.val := value ▸ Nat.lt_of_not_le ahead
            cases Library.ok_inj run
            exact ⟨q, waiting same pending, fun some_ => (some_ rfl).elim⟩
        | OnLowerProgress => cases Library.ok_inj run; exact ⟨q, waiting same trivial, fun some_ => (some_ rfl).elim⟩
      · cases Library.ok_inj run
        exact ⟨q, offered, fun _ => ⟨rfl, some_⟩⟩

end IpLayerTop
