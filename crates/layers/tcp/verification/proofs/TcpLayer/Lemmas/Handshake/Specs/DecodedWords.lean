import PzBe
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Cookie.CookieOf
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import FictionetLayerTcp.Groups.Tcp_may_open
import FictionetLayerTcp.Groups.cookie_Tcp_confirms_cookie

/-! # The octets that TCP reads before it decodes a segment

`asks_to_open`, `may_open`, `confirms_cookie` and the lookup of the pair read the octets of the header. They find what the
decoded segment has. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeSpecs

variable {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
  {seg : arrive.Seg} {len : Usize}

private theorem be16_eq (i j : Usize) (next : j.val = i.val + 1) : fictionet_proto_tcp.segment.be16 bytes i = (do
    let a ← Slice.index_usize bytes i
    let b ← Slice.index_usize bytes j
    ok (core.num.U16.from_be_bytes (Array.make 2#usize [a, b]))) := by
  obtain ⟨k, add, is⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  obtain rfl : k = j := UScalar.eq_of_val_eq (is.trans next.symm)
  simp only [fictionet_proto_tcp.segment.be16, add, bind_ok]

/-- The ports, the sequence and acknowledgment numbers and the control bits of a segment that decodes. -/
theorem decoded_words (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)) :
    fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes ∧
      TcpEffect.portsOf bytes = ok (decoded.fields.source_port, decoded.fields.destination_port) ∧
      be32 bytes 4#usize = ok decoded.fields.sequence ∧ be32 bytes 8#usize = ok decoded.fields.acknowledgment ∧
      Slice.index_usize bytes 13#usize = ok decoded.fields.flags := by
  obtain ⟨long, read, -⟩ := TcpLayerTopDataTakePredictedDecode.decode_received_ok_parts net bytes decoded decode
  unfold fictionet_proto_tcp.segment.fields at read
  obtain ⟨_, -, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, source, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, destination, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, sequence, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, acknowledgment, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, -, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, -, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, flags, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, -, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, -, read⟩ := Library.bind_ok_inv read
  obtain ⟨_, -, read⟩ := Library.bind_ok_inv read
  rw [← Library.ok_inj read]
  refine ⟨?_, ?_, sequence, acknowledgment, flags⟩
  · show fictionet_proto_tcp.segment.FIXED_LEN.val ≤ (Slice.len bytes).val
    rw [fictionet_proto_tcp.segment.FIXED_LEN_eq, Slice.len_val]
    exact long
  · rw [be16_eq 0#usize 1#usize rfl] at source
    rw [be16_eq 2#usize 3#usize rfl] at destination
    obtain ⟨_, a, source⟩ := Library.bind_ok_inv source
    obtain ⟨_, b, source⟩ := Library.bind_ok_inv source
    obtain ⟨_, c, destination⟩ := Library.bind_ok_inv destination
    obtain ⟨_, d, destination⟩ := Library.bind_ok_inv destination
    simp only [TcpEffect.portsOf, a, b, c, d, bind_ok, Library.ok_inj source, Library.ok_inj destination]

/-- A segment whose control bits are SYN, without RST and without ACK, asks to open. -/
theorem asks_of_flags (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (alone : decoded.fields.flags &&& (arrive.SYN ||| arrive.RST ||| arrive.ACK) = arrive.SYN) : asks_to_open bytes = ok true := by
  obtain ⟨long, -, -, -, flags⟩ := decoded_words decode
  simp only [asks_to_open, ge_iff_le, long, ↓reduceIte, flags, lift, bind_ok, alone, decide_true]

private theorem syn_only (x : BitVec 8) : x.toNat.testBit 1 = true → x.toNat.testBit 2 = false → x.toNat.testBit 4 = false →
    x &&& 22#8 = 2#8 := by
  revert x; decide

/-- A segment asks to open as its header says. -/
theorem asks_of_decoded (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (asks : TcpEffect.AsksToOpen decoded.fields.flags) : asks_to_open bytes = ok true := by
  obtain ⟨syn, rst, ack⟩ := asks
  rw [TcpLayerHas.has_bit _ _ 1 (by rw [arrive.SYN_eq]; rfl)] at syn
  rw [TcpLayerHas.has_bit _ _ 2 (by rw [arrive.RST_eq]; rfl)] at rst
  rw [TcpLayerHas.has_bit _ _ 4 (by rw [arrive.ACK_eq]; rfl)] at ack
  have alone := syn_only decoded.fields.flags.bv (Library.ok_inj syn) (Library.ok_inj rst) (Library.ok_inj ack)
  refine asks_of_flags decode ?_
  simp only [arrive.SYN_eq, arrive.RST_eq, arrive.ACK_eq]
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat alone)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {now : U64}
  {token : U16 × U32}

/-- The segment asks to open a connection, or it confirms a cookie of `s`. -/
def Opening (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (seg : arrive.Seg) (now : U64) :
    Prop :=
  TcpEffect.AsksToOpen seg.flags ∨ ∃ token, cookie.Tcp.cookie_of mem s ends seg now = ok (some token)

/-- A segment that opens a connection may open one. -/
theorem may_open_of_opening (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (read : arrive.seg_of decoded len = ok seg) (opening : Opening mem s ends seg now) : Tcp.may_open mem s bytes = ok true := by
  cases TcpEffect.seg_of_to_run read
  unfold Tcp.may_open
  rcases opening with asks | ⟨_, token_⟩
  · simp only [asks_of_decoded decode asks, bind_ok, ↓reduceIte]
  · obtain ⟨long, -, -, -, flags⟩ := decoded_words decode
    obtain ⟨sent, ack⟩ : s.cookie_sent_at.isSome ∧ decoded.fields.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) =
        arrive.ACK := by
      cases (TcpEffect.Cookie.cookie_of_effect mem s ends _ now _).mp token_ with
      | validated sent flags | probed sent flags => exact ⟨by rw [sent]; rfl, flags⟩
    have order : arrive.SYN ||| arrive.RST ||| arrive.ACK = arrive.SYN ||| arrive.ACK ||| arrive.RST := by
      simp only [arrive.SYN_eq, arrive.RST_eq, arrive.ACK_eq]; decide
    have none_ : decide (arrive.ACK = arrive.SYN) = false := by simp only [arrive.SYN_eq, arrive.ACK_eq]; decide
    simp only [asks_to_open, ge_iff_le, long, ↓reduceIte, flags, lift, bind_ok, order, ack, none_, Bool.false_eq_true,
      core.option.Option.is_some, sent, decide_true]

/-- A listener confirms a cookie before the segment is decoded as it does after. -/
theorem confirms_of_cookie (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (read : arrive.seg_of decoded len = ok seg) {i : Usize} {row : conn.Conn Bf Rn}
    (there : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (listens : row.incarnation.state = .Listen) (token_ : cookie.Tcp.cookie_of mem s ends seg now = ok (some token)) :
    cookie.Tcp.confirms_cookie mem s (some i) ends bytes now = ok true := by
  cases TcpEffect.seg_of_to_run read
  obtain ⟨-, -, sequence, acknowledgment, flags⟩ := decoded_words decode
  have same := token_
  unfold cookie.Tcp.cookie_of at same
  simp only [cookie.Tcp.confirms_cookie, there, listens, sequence, acknowledgment, flags, cookie.Tcp.cookie_of, bind_ok,
    ↓reduceIte]
  dsimp only at same
  rw [same]
  simp only [bind_ok]
  rfl

end TcpLayerTopHandshakeSpecs
