import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Predicted.Fall
import TcpLayer.Lemmas.Data.General.RowWith

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopCloseArriveFinTake

/-- The FIN bit read the way `arrive.has` reads it. -/
theorem fin_testBit (f : U8) : (TcpProtoSpec.Flags.ofNat f.val).fin = f.val.testBit 0 := by
  have h1 := TcpLayerArrive.has_fin f
  have h2 := TcpLayerHas.has_bit f arrive.FIN 0 (by simp [arrive.FIN_eq])
  rw [h1] at h2
  exact Result.ok_injective h2

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `arrive_row_with` and `arrive_open_with` on a FIN segment -/

/-- `arrive_row_with` on a row the tick leaves ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 runs `arrive_open_with` on it. -/
theorem arrive_row_with_fin_spec (row row1 : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (htick : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM row now = ok row1)
    (hst : row1.state = .Established ∨ row1.state = .FinWait1 ∨ row1.state = .FinWait2) :
    arrive_row_with iR iM eR eM row key decoded seg bytes net sp dp ce twOffers now =
      arrive.Conn.arrive_open_with iR iM eR eM row1 decoded seg bytes ce twOffers :=
  TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM row row1 key decoded seg
    bytes net sp dp ce twOffers now htick
    (by rcases hst with h | h | h <;> simp [TcpLayerTopDataGeneralRowWith.OpenWithState, h])

/-- A segment with <FIN> fails the header prediction: its control bits among
SYN, RST, FIN, URG, ECE, CWR and ACK are not exactly ACK. -/
theorem fin_not_head (c : conn.Conn B E) (seg : arrive.Seg)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true) :
    ¬ TcpLayerTopDataGeneralPredictedFall.PredHead iR iM eR eM c seg := by
  intro hh
  have hv := congrArg UScalar.val hh.flags
  rw [UScalar.val_and] at hv
  have hm : (((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) : U8).val = 255 - 8 := by
    simp [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]
  have ha : (arrive.ACK : U8).val = 16 := arrive.ACK_val
  rw [hm, ha] at hv
  have hb := congrArg (fun n => Nat.testBit n 0) hv
  simp only [Nat.testBit_and] at hb
  rw [fin_testBit] at hfin
  rw [hfin] at hb
  revert hb
  decide

/-- With <FIN>, neither header-predicted branch of `arrive_open` is taken. -/
theorem fin_not_predicted (c : conn.Conn B E) (seg : arrive.Seg)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true) :
    (∀ w rm, ¬ TcpLayerTopDataGeneralPredictedFall.PredData iR iM eR eM c seg w rm) ∧
    (∀ ack, ¬ TcpLayerTopDataGeneralPredictedFall.PredAck iR iM eR eM c seg ack) :=
  ⟨fun _ _ h => fin_not_head iR iM eR eM c seg hfin h.head,
   fun _ h => fin_not_head iR iM eR eM c seg hfin h.head⟩

/-- `arrive_open` on a segment with <FIN> answers what
`arrive_open_general_with` answers with no SACK blocks and no CE mark. -/
theorem arrive_open_fin (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg)
    (bytes : Slice U8) (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false = ok (r, x) := by
  obtain ⟨hd, ha⟩ := fin_not_predicted iR iM eR eM c seg hfin
  have hg := TcpLayerTopDataGeneralPredictedFall.arrive_open_fall iR iM eR eM c x r seg bytes hd ha h
  rw [TcpEffect.arrive_open_general_eq] at hg
  exact hg

/-- `arrive_open_with` on a segment with <FIN>, on a row not in TIME-WAIT,
answers what `arrive_open_general_with` answers: with the decoded SACK blocks
and the CE mark when SACK blocks with <ACK> or a CE mark under ECN select it,
else with none. -/
theorem arrive_open_with_fin (c x : conn.Conn B E) (r : arrive.Reply)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ce twOffers : Bool) (hne : c.state ≠ .TimeWait)
    (inactive : c.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (h : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ce twOffers = ok (r, x)) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
        decoded.options.sack decoded.options.sack_len ce = ok (r, x) ∨
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false = ok (r, x) := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec iR iM eR eM c decoded seg bytes
    ce twOffers hne inactive] at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr (arrive_open_fin iR iM eR eM c x r seg bytes hfin h)

end TcpLayerTopCloseArriveFinTake
