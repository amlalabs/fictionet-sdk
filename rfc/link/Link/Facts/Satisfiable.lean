import Link.Facts.NdHost
import Link.Facts.WireFormat
import Link.Spec.Satisfiable

section

namespace Link.Model

/-! ## Functions that meet the wire rules -/

/-- The pad a sender adds: zero octets up to minFrameSize, nothing for a frame
already that long (IEEE 802.3 clause 3.2.8; RFC 894 "padded (with octets of
zero)"). -/
def padLength (r : Eth.Request) : Nat :=
  Eth.minFrameNoFcs - ((Eth.header r).length + r.body.data.length)

/-- The frame `r` is sent in: its header, its data and a zero pad. -/
def frame (r : Eth.Request) : Bytes :=
  Eth.header r ++ r.body.data ++ List.replicate (padLength r) 0

/-- The checks `Eth.Encodes` makes of a request, as a computation. -/
def sendable (r : Eth.Request) : Bool :=
  !Eth.isGroup r.src
  && decide ((Eth.header r).length + r.body.data.length ≤ Eth.FrameLimit.envelope.withoutFcs)
  && (match r.body with
      | .llc d => decide (d.length ≤ Eth.maxClientData)
      | .typed et _ => decide (Eth.minType ≤ et ∧ et < 65536) && (r.tag.isSome || et != Eth.tpidCTag))
  && (match r.tag with
      | some t => t.vid.val != Eth.reservedVid
      | none => true)

theorem encodes_frame {r : Eth.Request} (h : sendable r = true) :
    Eth.Encodes r (frame r) ∧ Eth.ZeroPadded r (frame r) := by
  obtain ⟨dst, src, tag, body⟩ := r
  simp only [sendable, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨ind, size⟩, bodyOk⟩, vidOk⟩ := h
  have hl := Eth.header_length ⟨dst, src, tag, body⟩
  refine ⟨⟨ind, size, ?_, ?_, ?_, ?_, List.replicate (padLength ⟨dst, src, tag, body⟩) 0, ?_, rfl⟩,
    ⟨_, fun x m => (List.mem_replicate.mp m).2, rfl⟩⟩
  · intro d e; cases e; simpa using bodyOk
  · intro et d e; cases e; simp at bodyOk; exact ⟨bodyOk.1, bodyOk.2.1⟩
  · intro ht d e; cases e; simp only at ht; subst ht; simp [Eth.tpidCTag] at bodyOk
  · intro t ht; cases ht; simpa using vidOk
  · simp only [padLength, List.length_replicate, Eth.padLengthOk, Eth.minFrameNoFcs] at *
    rw [hl]; omega

/-- RFC 4861 sections 4.1 and 6.3.7: the Router Solicitation a host with no
address sends from the unspecified address to all-routers. -/
theorem rs_encodes : Nd.Encodes Examples.soliciting .none .rs [] Examples.rsIp Examples.rsWire := by
  refine ⟨Examples.soliciting_wellFormed, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide +kernel, by simp, rfl, by decide, by decide, by decide, by decide, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · exact ⟨Or.inr ⟨by decide, by simp [Examples.soliciting]⟩, fun _ => rfl, rfl⟩

theorem router_wellFormed : Examples.router.WellFormed := by
  simp [Nd.Receiver.WellFormed, Examples.router]

end Link.Model
namespace Link.HostModel
open Nd Nd.Host
/-! ### ARP (RFC 826, RFC 1122 section 2.3.2) -/

def station : Arp.Station := ⟨Arp.hrdEthernet, xMac.toList, [(Eth.etherTypeIPv4, Examples.xIp)]⟩

end Link.HostModel

end
