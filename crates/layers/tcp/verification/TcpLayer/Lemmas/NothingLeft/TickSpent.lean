import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef
import TcpLayer.Inv.TopInv.RowDefs.TextKept

/-! # A row that has sent all that one millisecond allows, read in its log

With Timestamps fewer than 2^31 octets go in one millisecond (RFC 7323 5.4). The octets the row counts for its
last millisecond are those of the segments the log has at that time (`ts_sync`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNothingLeft

/-- The octets sent at the time `t` are those sent up to it, less those sent up to the time before. -/
theorem octets_at (tr : List Event) (t : Nat) :
    (((txs tr).filter (·.t = t)).map (·.seg.data.length)).sum =
      bytesSent tr t - (if t = 0 then 0 else bytesSent tr (t - 1)) := by
  suffices split_ : bytesSent tr t =
      (if t = 0 then 0 else bytesSent tr (t - 1)) + (((txs tr).filter (·.t = t)).map (·.seg.data.length)).sum by
    omega
  unfold bytesSent
  induction txs tr with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases Nat.lt_trichotomy x.t t with before | rfl | after
    · have in_ : x.t ≤ t := by omega
      have early : x.t ≤ t - 1 := by omega
      have positive : t ≠ 0 := by omega
      have other : x.t ≠ t := by omega
      simp only [in_, early, positive, other, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.sum_cons] at ih ⊢
      omega
    · by_cases zero : x.t = 0
      · simp only [zero, Nat.le_refl, decide_true, ↓reduceIte, List.map_cons, List.sum_cons] at ih ⊢
        omega
      · have late : ¬ x.t ≤ x.t - 1 := by omega
        simp only [Nat.le_refl, late, zero, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          List.map_cons, List.sum_cons] at ih ⊢
        omega
    · have out : ¬ x.t ≤ t := by omega
      have out_ : ¬ x.t ≤ t - 1 := by omega
      have other : x.t ≠ t := by omega
      simp only [out, out_, other, decide_false, ↓reduceIte, Bool.false_eq_true] at ih ⊢
      exact ih

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {deviceMtu : U32} {l : List (CallsEv Msg)}

/-- One octet more at `t` would make 2^31 with one value of the timestamp clock. -/
theorem tick_spent {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat}
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) (four : HasFourTuple row.state)
    (notSyn : row.state ≠ .SynSent) (full : StampFull row) (reached : row.now.val ≤ t)
    (current : t ≤ row.send_cold.ts_bytes_at.val) :
    inc.agreed.tsOk = true ∧ 2 ^ 31 ≤ (((txs inc.proto).filter (·.t = t)).map (·.seg.data.length)).sum + 1 := by
  obtain ⟨-, -, at_, -, count, -⟩ := same.ts_sync four full.stamps
  obtain rfl : t = row.send_cold.ts_bytes_at.val := by omega
  have on := (same.agreed_sync four notSyn).2.2.2.1
  rw [full.stamps] at on
  have := full.full
  refine ⟨on, ?_⟩
  rw [octets_at, count]
  omega

end TcpLayerNothingLeft
