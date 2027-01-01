import IpLayer.Top.PutOff
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Routed.SilentRouter
import IpLayer.Top.Settings.CallsAt

/-! # The link gives a next hop up -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerDropTo IpLayerId4 IpLayerAcceptance.Runs
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- **The link did not reach a next hop**: the host tries its routers from the next one on when the hop was silent, and a
Redirect to it is no longer in force. -/
theorem CallsAt.arrive_unreachable (here : CallsAt mem c₀ limits h k s st) (now : U64)
    (notice : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    let lost := Whole.Ev.linkUnreachable (RfcFormIpReading.ipAddrOf notice.next_hop) (notice.reason matches .NoAnswer)
    ∃ s' es q i' wait, let st' := IpEvolvedState.after { st with q } lost (hopLost notice.next_hop q)
      (ipCompletionNativeLayer mem).arrive s now (.Unreachable notice) = ok (.Done, s') ∧
      ReasonedRun c₀ st k.ids (es ++ [.evolved (.normal lost)]) st' i' ∧
      CallsAt mem c₀ limits { h with routes4 := st'.tried4, routes6 := st'.tried6 }
        { k with ids := i', redirect := redirectPast (addrOf notice.next_hop) k.redirect, offered := none, wait } s' st' ∧
      (wait = k.wait ∨ wait = none) ∧ q.six = st.q.six ∧
      (es = [] ∧ q = st.q ∨ (∃ keep4 keep6, es = [.evolved (.normal (.age (st.clock now) keep4 keep6))]) ∧
        q.aged = st.clock now) := by
  have laws := here.at_.inv.memLaws
  obtain ⟨rows4, read4, -, is4⟩ := here.rows4
  obtain ⟨rows6, read6, -, is6⟩ := here.rows6
  obtain ⟨s', es, q, run, steps, at_, six, places, times⟩ := here.at_.arrive_unreachable ⟨_, read4, is4⟩ ⟨_, read6, is6⟩ now notice
  have fit := IpEffect.arrive_fit (now := now) (below := .Unreachable notice) laws run
  have read := fit.1.groupsRead
  have redirect : redirOf s'.host = redirectPast (addrOf notice.next_hop) k.redirect := by
    obtain ⟨view, reads⟩ := IpReads.exists laws s
    obtain ⟨_, reads', same⟩ := arrive_unreachable_redirect4 laws run view reads
    rwa [reads'.redirect4, reads.redirect4, here.redirect] at same
  have waits : waitOf s' = k.wait ∨ waitOf s' = none :=
    (arrive_deferral (now := now) (below := .Unreachable notice) laws run).imp
      (fun ⟨at_, retry⟩ => by rw [here.wait, waitOf, waitOf, at_, retry])
      fun ⟨at_, retry⟩ => by simp [waitOf, at_, retry]
  have clock : q.aged = s'.host.now.val ∧ st.q.aged ≤ q.aged := by
    rw [here.aged]
    rcases times with ⟨-, rfl, same⟩ | ⟨-, same, later⟩
    · rw [same, here.aged]; exact ⟨rfl, le_rfl⟩
    · rw [same, later]; exact ⟨rfl, Nat.le_max_right ..⟩
  refine ⟨s', es, q, _, _, run, here.ids ▸ steps, here.after at_
    (by rw [show s'.host.reports = s.host.reports from congrArg (·.2.2.2.2.2) read]; exact fit.1) (places ▸ here.room6)
    (here.errors4.kept clock.2 fit.2) (here.reports.kept read) (by dsimp only [hopLost]; rw [six]; exact here.held) clock.1
      redirect, waits, six, times.imp (fun ⟨none_, same, _⟩ => ⟨none_, same⟩) fun ⟨aging, same, later⟩ => ?_⟩
  rw [IpEvolvedState.clock, here.aged, ← later]
  exact ⟨aging, same⟩

end IpLayerTop
