import Ip.Witnesses.Fixtures
import Ip.Facts.IdentificationUnique

section

namespace FictionetSpec.Ip.Host
namespace Witness
/-- Negative witness (RFC 8201 5.2): with one estimate per destination, a
Packet Too Big about `k6` that records the estimate under `k6` itself, leaving
the destination's estimate at 1500, is not what the rule allows. -/
theorem perDestination_wrongKey_rejected : ¬ TooBigReceived6 cfgDest st0 7 k6 1400 true stOwnKey := by
  intro h
  have := (tooBig6_estimate rfl rfl (by decide) h).1
  revert this
  decide +kernel

/-- Positive witness (RFC 8201 4: "If a node receives a Packet Too Big message
reporting a next-hop MTU that is less than the IPv6 minimum link MTU, it must
discard it"): a report of 1000 keeps the state. -/
theorem perDestination_below1280_kept : TooBigReceived6 cfgDest st0 7 k6 1000 true st0 := by
  unfold TooBigReceived6
  rw [ite_eq_right (by decide)]

/-- Positive witness (RFC 8201 4: "Nodes should appropriately validate the
payload of ICMPv6 PTB messages to ensure these are received in response to
transmitted traffic"): a Packet Too Big quoting no packet this node sent may
be discarded. -/
theorem perDestination_forged_kept : TooBigReceived6 cfgDest st0 7 k6 1400 false st0 := by
  unfold TooBigReceived6
  rw [ite_eq_left (by decide)]
  exact Or.inl ⟨rfl, rfl⟩

/-- Negative witness (RFC 8201 4: "When a node receives a Packet Too Big
message, it must reduce its estimate of the PMTU for the relevant path"): one
quoting a packet this node sent may not be ignored. -/
theorem perDestination_sent_kept_rejected : ¬ TooBigReceived6 cfgDest st0 7 k6 1400 true st0 := by
  intro h
  have := (tooBig6_estimate rfl rfl (by decide) h).1
  revert this
  decide +kernel

end Witness
end FictionetSpec.Ip.Host

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.TxFragWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Witness
/-- Positive witness (RFC 6864 §4.2): repeating `ID = 0` on two atomic (`DF = 1`)
datagrams within the same MDL satisfies `Ipv4IdentificationUnique`. -/
theorem rfc6864_pos_atomic_repeat_id0_unique :
    Ipv4IdentificationUnique 120000 [(0, atomicZeroId), (1, atomicZeroId)] := by
  refine Ipv4IdentificationUnique.iff_pairs.mpr ⟨by decide, ?_⟩
  intro i j t1 t2 d1 d2 _ hi hj hna1 _ _ _
  have hmem1 : (t1, d1) ∈ [(0, atomicZeroId), (1, atomicZeroId)] := List.mem_of_getElem? hi
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem1
  rcases hmem1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd rfc6864_pos_atomic_df1_id0 hna1

end FictionetSpec.Ip.TxFragWitnesses

end
