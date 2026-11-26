import TcpLayerArrive

/-! # Phase 1 (`Handshake`): `arrive_open_with` on a `SYN-RECEIVED` row

Per-function `*_spec` lemmas taking a `SYN-RECEIVED` row's arrival from
`arrive_open_with` down to `arrive_open_general_with` (RFC 9293 §3.10.7.4):

* `wire_ok`: `seq.wire` is total.
* `can_reopen_time_wait_not_tw_spec`: only a `TIME-WAIT` row reopens.
* `arrive_open_synReceived_spec`: `arrive_open` on a `SYN-RECEIVED` row never
  takes the header-predicted path (it needs `ESTABLISHED`): `arrive_open_general`.
* `arrive_open_with_synReceived_spec`: `arrive_open_with` on a `SYN-RECEIVED`
  row is `arrive_open_general_with`, with the segment's SACK blocks and CE
  mark or none of them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvOpen

theorem wire_ok (x : U64) : ∃ w, seq.wire x = ok w := by
  unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩

theorem can_reopen_time_wait_not_tw_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (h : c.incarnation.state ≠ .TimeWait) :
    arrive.Conn.can_reopen_time_wait bR bM eR eM c sg = ok false := by
  unfold arrive.Conn.can_reopen_time_wait arrive.Conn.time_wait_syn_freshness
  cases hs : c.incarnation.state <;> first | exact absurd hs h | simp [hs]

private theorem rebind_self {B E : Type} (c : conn.Conn B E) (S : conn.State) (I : conn.Idle)
    (T : conn.Stamps) (F : conn.Fin)
    (h1 : c.incarnation.state = S) (h2 : c.incarnation.idle = I) (h3 : c.incarnation.agreed.stamps = T) (h4 : c.incarnation.send.fin = F) :
    ({ c with incarnation.state := S, incarnation.idle := I, incarnation.agreed := { c.incarnation.agreed with stamps := T },
              incarnation.send := { c.incarnation.send with fin := F } } : conn.Conn B E) = c := by
  subst h1 h2 h3 h4; rfl

/-- `arrive_open` on a `SYN-RECEIVED` row: the header-predicted path
needs `ESTABLISHED`, so the segment takes `arrive_open_general`. -/
theorem arrive_open_synReceived_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) (h : c.incarnation.state = .SynReceived) :
    arrive.Conn.arrive_open bR bM eR eM c sg bytes =
      arrive.Conn.arrive_open_general bR bM eR eM c sg bytes := by
  obtain ⟨w, hw⟩ := wire_ok c.incarnation.recv.next
  have hbp := TcpLayerArrive.paws_rejects_fields_eq bR bM eR eM c sg.flags sg.stamps
  unfold arrive.Conn.arrive_open
  simp only [lift, bind_ok]
  rw [hw]
  simp only [h]
  cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;> cases ht : c.incarnation.agreed.stamps <;>
    simp only [bind_ok, uncurry_apply_pair] <;>
    simp only [← h, ← hi, ← ht, ← hf] <;>
    rw [hbp, bind_ok] <;>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `arrive_open_with` on a `SYN-RECEIVED` row:
`arrive_open_general_with` on the row, with the segment's SACK blocks and its
CE mark (when SACK blocks came with an ACK and SACK is on, or CE came and ECN
is on), else with none (`arrive_open_general`). -/
theorem arrive_open_with_synReceived_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hsr : c.incarnation.state = .SynReceived) :
    ∃ (sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool),
      arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ends ce now =
        arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes sack sackLen ce' ∧
      (ce' = true → ce = true) := by
  unfold arrive.Conn.arrive_open_with
  have absent : arrive.Conn.time_wait_syn_freshness bR bM eR eM c sg = ok none := by
    simp [arrive.Conn.time_wait_syn_freshness, hsr]
  rw [absent, bind_ok]
  obtain ⟨ha, hha⟩ : ∃ ha, arrive.has sg.flags arrive.ACK = ok ha := by
    unfold arrive.has; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  rw [hha, bind_ok]
  have hag : ∀ (e : conn.Ecn) (k : conn.Sack), c.incarnation.agreed.ecn = e → c.incarnation.agreed.sack = k →
      ({ c with incarnation.agreed := { c.incarnation.agreed with sack := k, ecn := e } } : conn.Conn B E) = c := by
    intro e k h1 h2; subst h1 h2; rfl
  cases he : c.incarnation.agreed.ecn <;> cases hk : c.incarnation.agreed.sack <;>
    simp only [bind_ok, uncurry_apply_pair] <;>
    rw [hag _ _ he hk] <;>
    split <;>
    first
    | exact ⟨_, _, _, rfl, fun h => h⟩
    | exact ⟨_, _, _, by rw [arrive_open_synReceived_spec bR bM eR eM c sg bytes hsr]; rfl,
        fun h => by cases h⟩

end TcpLayerTopHandshakeSynRecvOpen
