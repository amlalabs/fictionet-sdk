import Library
import FictionetLayerTcp
import TcpSegment
import CodecMeaning.Copy
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Lemmas.Calls.FindEstablishedEnds
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec

/-! # What `Tcp::take_predicted_state_ack` read when it answered

`take_predicted_state_ack` (layers/tcp/src/lib.rs) answers `some` only for a pure
ACK on a row in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK.
`take_predicted_state_ack_some`: when it answers, the octets are exactly a header
of 5 or 8 words with control bits ACK alone and options `parseOptions`
reads, and the checksum it computed from the row's ends is the segment's own
checksum sum. A sum that does not check answers `Dropped` and leaves the host
as it was; one that checks answers `Row` at the row's place.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerCalls

open TcpLayerAcceptable (ok_of_spec)

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

variable {M Bf Rn Rw Ow : Type}

/-- A conditional that answered `r` took one of its branches. -/
private theorem ite_cases' {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simpa [hc] using h⟩
  · exact Or.inr ⟨hc, by simpa [hc] using h⟩

open Lean Elab Tactic Meta in
/-- Split every pair in the context into its two parts. -/
local elab "split_pairs''" : tactic => do
  let rec loop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      let g ← getMainGoal
      let found ← g.withContext do
        for ldecl in (← getLCtx) do
          if ldecl.isImplementationDetail then continue
          let ty ← instantiateMVars ldecl.type
          if ty.isAppOfArity ``Prod 2 then return some ldecl.fvarId
        return none
      match found with
      | none => pure ()
      | some fv =>
        let subgoals ← g.cases fv
        replaceMainGoal (subgoals.toList.map (·.mvarId))
        loop fuel
  loop 16

theorem take_predicted_state_ack_some (mem : memory.Memory M Bf Rn Rw Ow)
    (s s2 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64) (a : Arrived)
    (network : fictionet_proto_tcp.segment.Network) (ends : conn.Ends)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (w0 seq_wire ack_wire w3 w4 i2 i4 i5 : U32) (header_len : Usize)
    (h20 : 20 ≤ bytes.length)
    (hw0 : be32 bytes 0#usize = ok w0)
    (hi2 : w0 >>> 16#i32 = ok i2)
    (hseqw : be32 bytes 4#usize = ok seq_wire)
    (hackw : be32 bytes 8#usize = ok ack_wire)
    (hw3 : be32 bytes 12#usize = ok w3)
    (hi4 : w3 >>> 28#i32 = ok i4)
    (hi5 : w3 >>> 16#i32 = ok i5)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hhlen : UScalar.cast UScalarTy.Usize i4 * 4#usize = ok header_len)
    (hends : ends_of network (UScalar.cast UScalarTy.U16 i2) (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) =
      ok ends)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hback : back (some row) = s.rows)
    (hends_row : row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen →
      row.incarnation.ends = ends)
    (h : Tcp.take_predicted_state_ack mem s at_ bytes now = ok (some a, s2)) :
    let hd := TcpProtoSpec.parseHeader ⟪bytes.val⟫
    bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ∧
    (header_len.val = 20 ∨ header_len.val = 32) ∧
    header_len.val ≤ bytes.length ∧
    hd.srcPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 i2).val ∧
    hd.dstPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val ∧
    hd.dataOffset = header_len.val / 4 ∧
    hd.flags.syn = false ∧
    (∃ os, TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea ⟪bytes.val⟫) = .ok os) ∧
    ∃ sum v, CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val) ∧
      fictionet_codec.checksum.Internet.value sum = ok v ∧
      ((v ≠ 0#u16 ∧ a = .Dropped ∧ s2 = s) ∨ (v = 0#u16 ∧ a = .Row at_)) := by
  intro hd
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  have hnl : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    intro hlt
    have := (TcpLayerArrive.uscalar_lt_iff _ _).mp hlt
    rw [Slice.len_val] at this
    have h20u : (20#usize : Usize).val = 20 := by simp
    omega
  rw [TcpEffect.Tcp.take_predicted_state_ack_eq] at h
  simp only [hnl, ↓reduceIte, hseqw, hackw, hw3, hi4, hi5, hw4, hhlen, hlift, bind_ok, hmut,
    uncurry_apply_pair] at h
  -- the row's state: one of the five, or the guard fails
  obtain ⟨⟨st, b⟩, hsb, h⟩ := Library.bind_ok_inv h
  obtain ⟨w_rx, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨i14, b1⟩, hidl, h⟩ := Library.bind_ok_inv h
  obtain ⟨b2, -, h⟩ := Library.bind_ok_inv h
  rcases ite_cases' h with ⟨hg, h⟩ | ⟨-, h⟩
  swap
  · cases (Library.ok_pair_inj h).1
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hdo⟩, hlen⟩, hfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hg
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hdo hlen hfl
  have hst5 : st = row.incarnation.state ∧ row.incarnation.state ≠ .Closed ∧
      row.incarnation.state ≠ .Listen := by
    clear h
    cases hx : row.incarnation.state <;> simp only [hx] at hsb <;>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb <;>
      first | exact absurd hb Bool.false_ne_true | exact ⟨rfl, nofun, nofun⟩
  obtain ⟨rfl, hcl, hli⟩ := hst5
  have hi14 : i14 = row.incarnation.idle := by
    clear h
    cases hx : row.incarnation.idle <;> simp only [hx] at hidl <;>
      exact (Library.ok_pair_inj hidl).1.symm
  subst hi14
  -- the header: the octets are the header, 5 or 8 words, control bits ACK alone
  have hhl_val : header_len.val = (UScalar.cast UScalarTy.Usize i4).val * 4 := by
    have := TcpLayerArrive.mul_ok _ _ _ hhlen; simpa using this
  have hlen_eqv : bytes.length = header_len.val := by
    have := congrArg UScalar.val hlen; rwa [Slice.len_val] at this
  have hhl_le_len : header_len.val ≤ bytes.length := by omega
  obtain ⟨hhl_cases, hsrc, hdst, hdo_eq, hsyn_false⟩ :=
    take_predicted_header_facts bytes w0 w3 i2 i4 i5 header_len h20 hw0 hi2 hw3 hi4 hi5 hhlen hdo
      hfl
  have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
    have : 32 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
      cases network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    rcases hhl_cases with e | e <;> omega
  have hmx65 : bytes.length ≤ 65535 := by
    have : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ≤ 65535 := by
      cases network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    omega
  -- the options
  obtain ⟨⟨ag, opt_ok, opt_sum, stamps⟩, hopt, h⟩ := Library.bind_ok_inv h
  obtain ⟨opt_ok', opt_sum', stamps', hspec, hopt_lt, hopt_facts⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_options_spec mem bytes
      ({ row with incarnation.state := row.incarnation.state, incarnation.idle := row.incarnation.idle } :
        conn.Conn Bf Rn)
      i4 (UScalar.cast .U8 (i5 &&& 255#u32)) header_len hdo hhl_val hhl_le_len
  simp only [hlift, bind_ok, uncurry_apply_pair] at hspec
  have e := Library.ok_inj (hopt.symm.trans hspec)
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rcases ite_cases' h with ⟨hok, h⟩ | ⟨-, h⟩
  swap
  · cases (Library.ok_pair_inj h).1
  obtain ⟨hopt_mod, os, hos⟩ := hopt_facts hok
  have harea : TcpProtoSpec.optionArea ⟪bytes.val⟫ =
      ⟪(bytes.val.drop 20).take (header_len.val - 20)⟫ := by
    unfold TcpProtoSpec.optionArea TcpProtoSpec.headerLen TcpProtoSpec.fixedHeaderLen
    have hdo' : TcpProtoSpec.byteAt ⟪bytes.val⟫ 12 / 16 = header_len.val / 4 := hdo_eq
    rw [hdo']
    have h4d : 4 * (header_len.val / 4) = header_len.val := by rcases hhl_cases with e | e <;> omega
    rw [h4d, List.map_take, List.map_drop]
  -- the acknowledgment in range
  obtain ⟨ack, -, h⟩ := Library.bind_ok_inv h
  rcases ite_cases' h with ⟨-, h⟩ | ⟨-, h⟩
  swap
  · cases (Library.ok_pair_inj h).1
  -- the checksum, from the row's ends: the segment's own
  have hrow_ends := hends_row hcl hli
  have hports : ends.local_port = UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32) ∧
      ends.remote_port = UScalar.cast UScalarTy.U16 i2 := by
    cases network <;> unfold ends_of at hends <;> obtain rfl := Library.ok_inj hends <;> exact ⟨rfl, rfl⟩
  obtain ⟨hpc_flip, -, pc, hpc, hpc_lt⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.pseudo_const_flip_net network ends.network
      (by cases network <;> unfold ends_of at hends <;> obtain rfl := Library.ok_inj hends <;> exact ⟨rfl, rfl⟩)
  have hpcr : fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc := by
    rw [hrow_ends, hpc_flip, hpc]
  obtain ⟨i17, i19, hi17, hi19, hi19v⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.ends_sum_spec pc row.incarnation.ends.local_port
      row.incarnation.ends.remote_port hpc_lt
  have htxsum : i19.val = pc.val + (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val +
      (UScalar.cast UScalarTy.U16 i2).val := by
    rw [hi19v, hrow_ends, hports.1, hports.2]
  obtain ⟨-, hw0v, -⟩ := be32_facts bytes 0#usize 0 rfl w0 hw0
  obtain ⟨-, -, hsqm⟩ := be32_facts bytes 4#usize 4 rfl seq_wire hseqw
  obtain ⟨-, -, hakm⟩ := be32_facts bytes 8#usize 8 rfl ack_wire hackw
  obtain ⟨-, -, hw3m⟩ := be32_facts bytes 12#usize 12 rfl w3 hw3
  obtain ⟨-, -, hw4m⟩ := be32_facts bytes 16#usize 16 rfl w4 hw4
  simp only [Nat.reduceAdd] at hw0v hsqm hakm hw3m hw4m
  obtain ⟨i2', hi2', hi2v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
  have hi2v' : i2.val = w0.val >>> (16#i32 : I32).toNat := by
    rw [Library.ok_inj (hi2.symm.trans hi2')]; exact hi2v
  obtain ⟨i20, i22, i24, i26, i28, hdr_total, sum_hdr,
    hi20, hi22, hi24, hi26, hi28, hhdr_tot, hsum_hdr, hhdr_holds⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_hdr_total_spec network bytes pc i19 w0 i2
      seq_wire ack_wire w3 w4 _ header_len h20 hmx65 hpc hpc_lt htxsum hw0v hi2v' hsqm hakm hw3m hw4m
      hopt_lt hopt_mod hhl_le_len hhl_cases
  obtain ⟨v, hv, -⟩ := ok_of_spec (CodecMeaning.value_spec sum_hdr)
  simp only [hpcr, hi17, hi19, hi20, hi22, hi24, hi26, hi28, hhdr_tot, hsum_hdr, hv, bind_ok] at h
  have htake_all : bytes.val.take header_len.val = bytes.val :=
    List.take_of_length_le (by show bytes.length ≤ header_len.val; omega)
  have hholds_all : CodecMeaning.Holds sum_hdr (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val) := by
    rw [← htake_all]; exact hhdr_holds
  refine ⟨hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, ⟨os, by rw [harea]; exact hos⟩,
    sum_hdr, v, hholds_all, hv, ?_⟩
  by_cases hv0 : v = 0#u16
  · refine Or.inr ⟨hv0, ?_⟩
    subst hv0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    repeat' (first
      | exact (Option.some.inj (Library.ok_pair_inj h).1).symm
      | (have hi := ite_cases' h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
      | ((have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs''))
  · refine Or.inl ⟨hv0, ?_⟩
    have hne : (v != 0#u16) = true := by simpa using hv0
    simp only [hne, ↓reduceIte] at h
    obtain ⟨ha, hs2⟩ := Library.ok_pair_inj h
    have key : ∀ r, r = row →
        ({ s with rows := back (some r) } : Tcp M Bf Rn Rw Ow) = s := by
      rintro r rfl; rw [hback]
    exact ⟨(Option.some.inj ha).symm, hs2.symm.trans (key _ rfl)⟩

end TcpLayerCalls
