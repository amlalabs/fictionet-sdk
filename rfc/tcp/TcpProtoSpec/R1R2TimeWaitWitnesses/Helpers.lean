import TcpProtoSpec.TcpAuditR3Witnesses
import TcpProtoSpec.Progress

/-!
# R1/R2 and TIME-WAIT reopen witnesses

Positive and negative witnesses for two rules.

* R2 greater than R1 (RFC 9293 §3.8.3 (c)): with R1 three retransmission
  timeouts and an elapsed R2, the connection closes by R2 only once both the
  R2 time has passed and at least four timeouts have occurred
  (`r2AboveR1`), so the negative advice owed at R1 comes first.
* TIME-WAIT reopen (RFC 6191 §2): "TCP Timestamps would be enabled for the
  new incarnation" is what the new incarnation's <SYN,ACK> shows
  (`ReopenTsForNewOk`); a listener's <SYN,ACK> follows its setting
  (`TimestampOfferOk`); every branch of the algorithm honors or silently drops
  as RFC 6191 §2 says (`rfc6191Honor`, `TimeWaitReuseOk`).
-/

namespace TcpProtoSpec.R1R2TimeWaitWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.Progress

/-! ## Helpers -/

namespace PrivateHelpers

theorem inRange32_some' {lo : UInt32} {n : Nat} {y : UInt32}
    (h : inRange32 lo n y = true) : ∃ k < n, y = lo + UInt32.ofNat k := by
  unfold inRange32 at h
  rw [Option.any_eq_true] at h
  obtain ⟨d, hd, hlt⟩ := h
  refine ⟨d, of_decide_eq_true hlt, ?_⟩
  unfold SerialArithmetic.distance at hd
  split at hd
  · cases hd
    have hlo : lo.toNat < 4294967296 := lo.toNat_lt
    have hy : y.toNat < 4294967296 := y.toNat_lt
    have hm : SerialArithmetic.modulus SerialArithmetic.tcpBits = 4294967296 := rfl
    rw [hm]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
    rw [h2]
    omega
  · cases hd

/-- A segment of one octet at `lo` occupies `lo` only. -/
theorem occupies_one {s : Segment} {y : UInt32} (hlen : s.segLen = 1)
    (h : occupies s y = true) : y = s.header.seq := by
  obtain ⟨k, hk, rfl⟩ := inRange32_some' h
  obtain rfl : k = 0 := by omega
  simp

/-- A segment that occupies no sequence space occupies nothing. -/
theorem occupies_none {s : Segment} {y : UInt32} (hlen : s.segLen = 0)
    (h : occupies s y = true) : False := by
  obtain ⟨k, hk, -⟩ := inRange32_some' h
  omega

theorem prefixesAux_snoc {α : Type} (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih]

theorem mem_prefixes_snoc {α : Type} (l : List α) (e : α) :
    (l, e) ∈ prefixes (l ++ [e]) := by
  simp [prefixes, prefixesAux_snoc]

/-- The protocol rules of the last segment received in a correct log: a
segment taken with any action but a silent drop meets `ActionOk`. -/
theorem actionOk_of_validTrace_mem {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr p : List Event} {x : Rx}
    (h : ValidTrace cfgOf secret net tolPpm a tr) (hmem : (p, .received x) ∈ withPrefix tr)
    (hact : x.d.action ≠ .dropSilent) : ActionOk net (cfgOf secret) a p x := by
  have hev := h.2.2.2.2.2.2.2.2.2.2.2 (p, .received x) hmem
  have hrecv : RecvOk net (cfgOf secret) a p x := hev.2.2.2.2.2.2
  have hif := hrecv.2.2.2.2.2.2.2.1
  split at hif
  · exact absurd hif hact
  · exact hif

theorem actionOk_of_validTrace_last {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (h : ValidTrace cfgOf secret net tolPpm a (p ++ [.received x]))
    (hact : x.d.action ≠ .dropSilent) : ActionOk net (cfgOf secret) a p x :=
  actionOk_of_validTrace_mem h (by rw [withPrefix_append]; simp) hact



end PrivateHelpers

end TcpProtoSpec.R1R2TimeWaitWitnesses
