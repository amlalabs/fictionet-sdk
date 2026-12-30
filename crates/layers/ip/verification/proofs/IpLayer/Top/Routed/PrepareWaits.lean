import IpLayer.Lemmas.Queue.Front
import IpLayer.Step.PrepareRan
import IpLayer.Top.Routed.Expire
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.WakeAfterCalls

/-! # What IP waits for after `prepare`, on a host with any static routes

`RoutedAt.prepare_waits`: after `prepare`, whatever it answered, `WaitsAfter` holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerExpire Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- The host `host` inside a `prepare` at `now` from the state `s`, which asks for a wake at `want`. -/
private structure Inside (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now want : U64) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Prop where
  at_ : ∃ st, RoutedAt mem c₀ h { s with host } st
  clock : max (callNow now).val host.now.val = max (callNow now).val s.host.now.val
  want : host.want_wake = want
  /-- A host with static routes brings its clock to the call first. -/
  clocked : (h.routes4 = [] ∧ h.routes6 = []) ∨ (callNow now).val ≤ host.now.val

private theorem RoutedAt.no_routes_iff {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st) :
    IpEffect.NoRoutes s.host ↔ h.routes4 = [] ∧ h.routes6 = [] := by
  obtain ⟨rows4, _, most4, take4⟩ := at_.inv.routes4Take
  obtain ⟨rows6, _, most6, take6⟩ := at_.inv.routes6Take
  unfold IpEffect.NoRoutes
  rw [← take4, ← take6, triedOrder_eq_nil, triedOrder_eq_nil, ← List.length_eq_zero_iff, ← List.length_eq_zero_iff,
    List.length_take, List.length_take]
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

private theorem Inside.ticked {want eff : U64} {host next : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (inside : Inside mem c₀ h s now want host) (run : Host.tick mem host (callNow now) = ok (eff, next)) :
    Inside mem c₀ h s now want next := by
  obtain ⟨⟨_, at_⟩, clock, rfl, ticked⟩ := inside
  obtain ⟨at_, rfl, value⟩ := at_.ticked run
  rw [callNow_callNow] at value
  exact ⟨⟨_, at_⟩, by dsimp only at value ⊢; omega, rfl,
    ticked.imp id fun _ => by dsimp only; omega⟩

/-- **After `prepare`**, whatever it answered, each time IP waits for is after the clock. -/
theorem RoutedAt.prepare_waits {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (early : max (callNow now).val s.host.now.val < U64.max - 1)
    {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s')) :
    WaitsAfter mem s' now := by
  obtain ⟨want, h0, h2, h3, s1, ran⟩ := prepare_ran run
  have asked : RoutedAt mem c₀ h { s with host := { s.host with want_wake := want } } st :=
    at_.with_host (left := st.q.owed) (routedInv_frame at_.inv [.wantWake] [] (by ip_frame_same)
      (by ip_frame_same) (by routed_frame_rest)) rfl
  -- The clock, with static routes.
  have in0 : Inside mem c₀ h s now want h0 := by
    obtain ⟨_, timed⟩ | ⟨none_, rfl⟩ := ran.timed
    · have value := set_now_now_val mem _ _ _ timed
      rw [callNow_callNow] at value
      have at_ := asked.set_now timed
      rw [set_now_route_cache_eq] at timed
      cases Library.ok_inj timed
      exact ⟨⟨_, at_⟩, by dsimp only at value ⊢; omega, rfl, .inr (by dsimp only at value ⊢; omega)⟩
    · exact ⟨⟨_, asked⟩, rfl, rfl, .inl (at_.no_routes_iff.mp none_)⟩
  have in2 : Inside mem c₀ h s now want h2 := by
    have aged := ran.aged
    rw [IpLayerPmtu.path_mtu_clock_eq] at aged
    split at aged
    · obtain ⟨⟨_, _⟩, tick, aged⟩ := Library.bind_ok_inv aged
      cases Library.ok_inj aged
      exact in0.ticked tick
    · cases Library.ok_inj aged; exact in0
  -- The messages that no longer fit their paths.
  obtain ⟨⟨st3, at3⟩, clock3, want3, ticked3⟩ : Inside mem c₀ h s now want h3 := by
    obtain settled | rfl := ran.settled
    · obtain ⟨⟨_, at_⟩, clock, want, ticked⟩ := in2
      obtain ⟨_, at_, wantSame, from_, upTo⟩ := at_.settle_owed settled
      rw [callNow_callNow] at upTo
      exact ⟨⟨_, at_⟩, by dsimp only at from_ upTo; omega, wantSame.trans want,
        ticked.imp id (·.trans from_)⟩
    · exact in2
  have later := ran.later early
  -- The reassemblies whose time has come.
  suffices WaitsAfter mem s1 now by
    obtain ⟨want, reassembly, readable, routes⟩ := this
    rw [← ran.host] at want reassembly readable routes
    exact ⟨want, ran.reasm ▸ reassembly, readable, routes⟩
  obtain ⟨eff, value, _, expired⟩ | ⟨rfl, later1⟩ := ran.ended
  · have same : callNow eff = eff := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
    obtain ⟨_, _, st', run, post⟩ := expire_routed at3 eff (by rw [same]; dsimp only; omega)
    cases Library.ok_inj (run.symm.trans expired)
    rw [same] at post
    obtain ⟨clock1, clocked⟩ : max (callNow now).val s1.host.now.val = max (callNow now).val s.host.now.val ∧
        ((h.routes4 = [] ∧ h.routes6 = []) ∨ (callNow now).val ≤ s1.host.now.val) := by
      obtain ⟨_, rfl⟩ | ⟨_, clock⟩ := post.idle
      · exact ⟨clock3, ticked3⟩
      · rw [clock]; omega
    have ⟨readable, routes⟩ := post.at_.routes_later clocked (by omega)
    exact ⟨by rw [clock1, post.host]; dsimp only; rw [want3]; exact later,
      by have := post.earliest (by omega); omega, readable, routes⟩
  · have ⟨readable, routes⟩ := at3.routes_later ticked3 (by dsimp only; omega)
    refine ⟨by dsimp only; rw [clock3, want3]; exact later, ?_, readable, routes⟩
    obtain none_ | later1 := later1
    · have most : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      dsimp only
      rw [none_, most]
      omega
    · exact later1

end IpLayerTop
