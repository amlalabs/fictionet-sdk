import StackProofs.Top.Accept.StationsReplies
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTraceLinkIpv4

/-! # On Ethernet, each Redirect that IP took came in a frame

What the rules of IP call a Redirect from one router to another (`Redirected4`) is what the text says of a frame
(`RedirectedTo`). -/

open Aeneas Aeneas.Std fictionet_core
open IpLayerTop StackGlue.Poll
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

/-- One of the `frames` carries each Redirect that `below` has. -/
def RedirectsIn (frames : List (List U8)) (below : List Whole.Below) : Prop :=
  ∀ p link, .input (.ipv4 p link) ∈ below → IsRedirect4 p → ∃ frame ∈ frames,
    _root_.Link.Eth.carried (frame.map _root_.Link.ofWire) = some (_root_.Link.Eth.etherTypeIPv4, p)

/-- A Redirect of IP's log is one of the text. -/
theorem RedirectsIn.redirected {frames : List (List U8)} {below : List Whole.Below} {dst : U32} {from_ to_ : List UInt8}
    (came : RedirectsIn frames below) (said : Redirected4 below (natBytes 4 dst.val) from_ to_) :
    RedirectedTo frames dst.val (be32 from_ 0) (be32 to_ 0) := by
  obtain ⟨p, link, there, is, first, rfl, long, rfl, quotes⟩ := said
  obtain ⟨frame, inside, carries⟩ := came p link there is
  have message : (p.take (be16 p 2)).drop (byteAt p 0 % 16 * 4) = payload4 p := by rw [List.drop_take]; rfl
  refine ⟨frame, inside, p, carries, ?_⟩
  simp only [message, link_byteAt, link_be16At, link_be32At]
  refine ⟨is.1, first, (byteAt_payload4 (by omega)).trans is.2, be32_slice .., long, be32_slice .., quotes.imp ?_ ?_⟩
  · refine fun ⟨whole, quoted⟩ => ⟨whole, (be32_slice ..).trans ?_⟩
    rw [quoted]
    exact (Witness.be32_natBytes dst.val []).trans (Nat.mod_eq_of_lt (IpLayerWire.u32_lt dst))
  · refine .imp_left fun more => ?_
    have := Witness.byteAt_lt p 7
    simp only [v4MF, decide_eq_true_eq] at more
    change (((0 * 256 + byteAt p 6) * 256 + byteAt p 7) / 2 ^ 13 % 2 = 1)
    omega

/-- **On Ethernet, the frames that came carry each Redirect of a log** that took the packets IP was given. -/
theorem PublicReached.redirects_in {p : PublicProfile} {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (ethernet : m.base.medium = .Ethernet) {frames : List (List U8)}
    (came : ∀ frame, .below frame ∈ m.linkEvents → frame.bytes.val ∈ frames) {log : List IpNativeRoutedEv} {was}
    (crossed : StackGlue.Poll.Crossed m.base.ipCfg log was)
    (kept : log.flatMap (ipNativeRoutedBelow m.base.ipCfg) = Machines.Calls.tookBelow RfcFormIpReading.ipReading [] m.ipEvents) :
    RedirectsIn frames (IpLayerTop.takenIn m.base.ipCfg log) := fun p link took brings => by
  obtain ⟨_, _, up, rfl⟩ := mem_tookBelow_ipv4 [] _ (kept ▸ crossed.redirect_below took brings)
  obtain ⟨frame, there, carries⟩ := PublicReached.ipv4_came reached ethernet up
  exact ⟨_, came frame there, carries⟩

#print axioms RedirectsIn.redirected
#print axioms PublicReached.redirects_in

end StackAccept
