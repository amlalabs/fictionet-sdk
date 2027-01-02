import StackProofs.Top.Accept.StationsReplies
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTraceLinkIpv4

/-! # What the frames that came brought to IP

On bare IP, while no fragment comes, the Redirect in force came in one of the frames (`PublicReached.redirect_came`), and
no IPv4 reassembly is open (`PublicReached.closed4`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire)
open StackGlue.Poll PublicObservation

set_option autoImplicit false

namespace StackAccept

/-- The packet `f` is an ICMP Redirect that quotes a packet for `dst`. -/
def RedirectTo (f : List U8) (dst : Nat) : Prop :=
  octet f 9 = 1 ∧ octet f (octet f 0 % 16 * 4) = 5 ∧ long f (octet f 0 % 16 * 4 + 24) = dst

variable {p : PublicProfile} {state : p.State} {m next : PublicModel p} {read : List (List U8)}

/-- A frame Link took by the end of a step came before it, or the device gave it in the step. -/
theorem _root_.StackGlue.Poll.PublicModel.Follows.came {seen : List (PublicObservation p)} (follows : m.Follows seen next)
    (frames : linkDeviceFrames (links seen) = deviceLinkFrames seen) {frame} (there : .below frame ∈ next.linkEvents) :
    .below frame ∈ m.linkEvents ∨ ∃ f, .received f ∈ device seen ∧ f.val = frame.bytes.val := by
  refine (List.mem_append.mp (follows.linkEvents ▸ there)).imp_right fun new => ?_
  have given : .received frame.bytes.val ∈ deviceLinkFrames seen := frames ▸ List.mem_filterMap.mpr ⟨_, new, rfl⟩
  obtain ⟨event, here, is⟩ := List.mem_filterMap.mp given
  cases event with
  | received f => exact ⟨f, List.mem_filterMap.mpr ⟨_, here, rfl⟩, by simpa using is⟩
  | _ => cases is

/-- An IPv4 packet that IP took on bare IP is one of the frames. -/
private theorem PublicReached.packet_came (reached : PublicReached p state m) (bare : m.base.medium = .Ip)
    (came : ∀ frame, .below frame ∈ m.linkEvents → frame.bytes.val ∈ read)
    (kept : m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg) = Machines.Calls.tookBelow RfcFormIpReading.ipReading [] m.ipEvents)
    {packet link} (took : .input (.ipv4 packet link) ∈ m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg)) :
    ∃ f ∈ read, packet = ipWire f := by
  rw [kept] at took
  obtain ⟨_, _, there, rfl⟩ := mem_tookBelow_ipv4 [] _ took
  obtain ⟨frame, taken, is⟩ := PublicReached.bare_ipv4_came reached bare there
  exact ⟨_, came frame taken, by rw [is]⟩

private theorem be32_payload4 {b : List UInt8} {i : Nat} (inside : i + 4 ≤ (payload4 b).length) :
    be32 (payload4 b) i = be32 b (v4HeaderLen b + i) := by
  unfold be32 beNat
  refine List.foldl_ext _ _ _ fun acc k small => ?_
  rw [byteAt_payload4 (by have := List.mem_range.mp small; omega), Nat.add_assoc]

theorem PublicReached.redirect_came (reached : PublicReached p state m) (bare : m.base.medium = .Ip)
    (came : ∀ frame, .below frame ∈ m.linkEvents → frame.bytes.val ∈ read) (whole : ∀ f ∈ read, word f 6 % 16384 = 0)
    {r : U32 × U32 × U8 × U32} (is : redirOf state.ifaceState.stack.ip.host = some r) : ∃ f ∈ read, RedirectTo f r.2.1.val := by
  obtain ⟨⟨_, _, _, _, _, _, at_⟩, -⟩ := reached.ipRel
  obtain ⟨-, chain⟩ := (at_.control.hops reached.covered).routes.learned.reached (at_.inv.paths.inForce _ _ _ _ is)
  obtain ⟨_, -, _, _, took, brings, -, -, -, -, quotes⟩ := Relation.TransGen.tail'_iff.mp chain
  obtain ⟨f, there, rfl⟩ := PublicReached.packet_came reached bare came at_.kept.below
    (at_.control.crossed.redirect_below took brings)
  obtain ⟨long, quotes⟩ := quotes.resolve_right fun more => Bool.false_ne_true ((whole_ipWire (whole f there)).1.symm.trans more.1)
  have quoted : be32 (ipWire f) (v4HeaderLen (ipWire f) + 24) = r.2.1.val := by
    rw [← be32_payload4 long, be32_slice, quotes]
    exact (Witness.be32_natBytes r.2.1.val []).trans (Nat.mod_eq_of_lt (IpLayerWire.u32_lt _))
  obtain ⟨icmp, type⟩ := brings
  simp only [v4Protocol, v4HeaderLen, v4Ihl, byteAt_ipWire, be32_ipWire] at icmp type quoted
  exact ⟨f, there, icmp, type, quoted⟩

theorem PublicReached.closed4 (reached : PublicReached p state m) (bare : m.base.medium = .Ip)
    (came : ∀ frame, .below frame ∈ m.linkEvents → frame.bytes.val ∈ read) (whole : ∀ f ∈ read, word f 6 % 16384 = 0)
    {c e4 e6 r4 r6 st} (at_ : IpNativeUnifiedAt m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart c e4 e6 r4 r6
      state.ifaceState.stack.ip m.ipLog m.ipEvents st) : ∀ k r, (k, r) ∈ st.q.reasm → ¬ ∃ s d pr i, k = .v4 s d pr i := by
  intro k r held v4
  obtain ⟨-, -, -, _, _, took, part⟩ := ipNativeRoutedRuns_began4_below at_.runsInit at_.control.crossed.whole k r held v4
  obtain ⟨f, there, rfl⟩ := PublicReached.packet_came reached bare came at_.kept.below took
  exact part (whole_ipWire (whole f there))

#print axioms PublicReached.redirect_came
#print axioms PublicReached.closed4

end StackAccept
