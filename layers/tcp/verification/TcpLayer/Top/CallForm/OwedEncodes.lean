import RfcFormTcpCalls
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.Tcp.MatchesPeer
import TcpLayer.Effect.Tcp.MatchesPeerEarly
import TcpLayer.Effect.Tcp.MatchesRow
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.QuotedEnds
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.ConnectionLoop
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.EarliestNearMax

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

set_option quotPrecheck false in
scoped notation:max "erroredN " e:max =>
  (let hdrAt : Nat := if fictionet_interface_datagrams.Errored.start e = 0#u32 then 8 else 0
   let v6 : Bool :=
     decide (((fictionet_interface_datagrams.Errored.packet e).val.getD hdrAt 0#u8).val / 16 = 6)
   let src : TcpProtoSpec.Bytes :=
     if v6 then
       if hdrAt + 24 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octsN (((fictionet_interface_datagrams.Errored.packet e).val.drop (hdrAt + 8)).take 16)
       else List.replicate 16 0
     else
       if hdrAt + 16 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octsN (((fictionet_interface_datagrams.Errored.packet e).val.drop (hdrAt + 12)).take 4)
       else List.replicate 4 0
   let dst : TcpProtoSpec.Bytes :=
     if fictionet_interface_datagrams.Errored.start e = 0#u32 then src
     else if v6 then
       if 40 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octsN (((fictionet_interface_datagrams.Errored.packet e).val.drop 24).take 16)
       else List.replicate 16 0
     else
       if 20 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octsN (((fictionet_interface_datagrams.Errored.packet e).val.drop 16).take 4)
       else List.replicate 4 0
   let sd : Option TcpProtoSpec.Bytes :=
     match fictionet_interface_datagrams.Errored.specific e with
     | .Destination => some dst
     | .Own4 a => some (octsN a.val)
     | .Unknown | .Acquiring => none
   let hdr : TcpProtoSpec.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val ≤
         (fictionet_interface_datagrams.Errored.packet e).length then
       octsN ((fictionet_interface_datagrams.Errored.packet e).val.slice 0
         (fictionet_interface_datagrams.Errored.start e).val)
     else []
   let bytes : TcpProtoSpec.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val ≤
          (fictionet_interface_datagrams.Errored.end e).val ∧
        (fictionet_interface_datagrams.Errored.end e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octsN ((fictionet_interface_datagrams.Errored.packet e).val.slice
         (fictionet_interface_datagrams.Errored.start e).val
         (fictionet_interface_datagrams.Errored.end e).val)
     else []
   let orig : TcpProtoSpec.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val + 8 ≤
          (fictionet_interface_datagrams.Errored.upper e).val ∧
        (fictionet_interface_datagrams.Errored.upper e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octsN ((fictionet_interface_datagrams.Errored.packet e).val.slice
         ((fictionet_interface_datagrams.Errored.start e).val + 8)
         (fictionet_interface_datagrams.Errored.upper e).val)
     else []
   let quoted : TcpProtoSpec.Bytes :=
     if (fictionet_interface_datagrams.Errored.upper e).val ≤
          (fictionet_interface_datagrams.Errored.end e).val ∧
        (fictionet_interface_datagrams.Errored.end e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octsN ((fictionet_interface_datagrams.Errored.packet e).val.slice
         (fictionet_interface_datagrams.Errored.upper e).val
         (fictionet_interface_datagrams.Errored.end e).val)
     else []
   let msg : fictionet_interface_datagrams.IcmpMessage :=
     { kind := (fictionet_interface_datagrams.Errored.packet e).val.getD
         (fictionet_interface_datagrams.Errored.start e).val 0#u8
       code := (fictionet_interface_datagrams.Errored.packet e).val.getD
         ((fictionet_interface_datagrams.Errored.start e).val + 1) 0#u8
       rest := Std.Array.make 4#usize [
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 4) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 5) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 6) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 7) 0#u8 ] }
   ({ control :=
        { ipv6 := v6
          source := src
          destination := dst
          hopLimit := (fictionet_interface_datagrams.Errored.hop_limit e).val
          fragmentHeader := fictionet_interface_datagrams.Errored.fragment_header e
          header := hdr
          specDest := sd
          bytes := bytes }
      protocol := (fictionet_interface_datagrams.Errored.protocol e).val
      originalHeader := orig
      quoted := quoted
      message := msg } : TcpProtoSpec.IcmpError fictionet_interface_datagrams.IcmpMessage))

def netOf : fictionet_proto_tcp.segment.Network → TcpProtoSpec.Network
  | .V4 s d => .ipv4 s.bv d.bv
  | .V6 s d => .ipv6 s.bv d.bv

def localAddrOf : fictionet_proto_tcp.segment.Network → AddressesRoutes.Address
  | .V4 l _ => .v4 l.bv
  | .V6 l _ => .v6 l.bv

def remoteAddrOf : fictionet_proto_tcp.segment.Network → AddressesRoutes.Address
  | .V4 _ r => .v4 r.bv
  | .V6 _ r => .v6 r.bv

private theorem computedChecksum_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes) :
    TcpProtoSpec.computedChecksum (netSwap net) bs = TcpProtoSpec.computedChecksum net bs := by
  unfold TcpProtoSpec.computedChecksum
  rw [words16_append_even _ _ (pseudoHeader_even _ _),
    words16_append_even _ _ (pseudoHeader_even _ _),
    onesSum_append _ _ (words16_lt _) (words16_lt _),
    onesSum_append _ _ (words16_lt _) (words16_lt _),
    pseudoHeader_onesSum_swap]

private theorem checksumOk_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes) :
    TcpProtoSpec.checksumOk (netSwap net) bs = TcpProtoSpec.checksumOk net bs := by
  unfold TcpProtoSpec.checksumOk
  rw [computedChecksum_swap]

private theorem hasError_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (e : TcpProtoSpec.DecodeError) :
    TcpProtoSpec.HasError net bs e → TcpProtoSpec.HasError (netSwap net) bs e := by
  cases e <;>
    simp [TcpProtoSpec.HasError, maxSegmentLen_swap, checksumOk_swap]

theorem received_swap (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (out : TcpProtoSpec.RxOutcome) :
    TcpProtoSpec.Received net bs out → TcpProtoSpec.Received (netSwap net) bs out := by
  cases out with
  | accept seg =>
    simp only [TcpProtoSpec.Received, maxSegmentLen_swap, checksumOk_swap]
    exact id
  | drop e => exact hasError_swap net bs e
  | reset e => rintro ⟨hk, he⟩; exact ⟨hk, hasError_swap net bs e he⟩

theorem quoted_ends_ok (orig : Slice U8) :
    ∃ o, quoted_ends orig = ok o ∧
      ∀ src dst, o = some (src, dst) → ∃ net, network_of src dst = ok (some net) := by
  simp only [TcpEffect.quoted_ends_eq]
  by_cases hemp : orig.length = 0
  · have hb : core.slice.Slice.is_empty orig = ok true := by
      unfold core.slice.Slice.is_empty
      simp [List.isEmpty_iff_length_eq_zero, Slice.length] at hemp ⊢
      exact hemp
    rw [hb, bind_ok]
    exact ⟨none, by simp, fun _ _ h => by cases h⟩
  · have hb : core.slice.Slice.is_empty orig = ok false := by
      unfold core.slice.Slice.is_empty
      simp only [ok.injEq, decide_eq_false_iff_not]
      intro hnil
      apply hemp
      simp [Slice.length, hnil]
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hi, -⟩ := ok_of_spec (Slice.index_usize_spec orig 0#usize
      (by have : 0 < orig.length := Nat.pos_of_ne_zero hemp; simpa using this))
    obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i 4#i32 (by decide) (by decide))
    rw [hi, bind_ok, hi1, bind_ok]
    by_cases h6 : i1 = 6#u8
    · simp only [h6, ↓reduceIte]
      by_cases h40 : Slice.len orig < 40#usize
      · simp only [h40, ↓reduceIte]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · simp only [h40, ↓reduceIte]
        have hge : 40 ≤ orig.length := by
          have : ¬ (Slice.len orig).val < 40 := h40
          rw [Slice.len_val] at this; omega
        obtain ⟨⟨s1, d1⟩, hloop⟩ := quoted_ends_loop_ok orig hge 16 _ _ 0#usize (by simp)
        rw [hloop, bind_ok]
        exact ⟨some (.V6 s1, .V6 d1), rfl, fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V6 (core.num.U128.from_be_bytes s1) (core.num.U128.from_be_bytes d1),
            by simp [TcpEffect.network_of_eq, lift]⟩⟩
    · simp only [h6, ↓reduceIte]
      by_cases h20 : Slice.len orig < 20#usize
      · simp only [h20, ↓reduceIte]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · simp only [h20, ↓reduceIte]
        have hge : 20 ≤ orig.length := by
          have : ¬ (Slice.len orig).val < 20 := h20
          rw [Slice.len_val] at this; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec (Slice.index_usize_spec orig 12#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec orig 13#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i5, hi5, -⟩ := ok_of_spec (Slice.index_usize_spec orig 14#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i6, hi6, -⟩ := ok_of_spec (Slice.index_usize_spec orig 15#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i7, hi7, -⟩ := ok_of_spec (Slice.index_usize_spec orig 16#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i8, hi8, -⟩ := ok_of_spec (Slice.index_usize_spec orig 17#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i9, hi9, -⟩ := ok_of_spec (Slice.index_usize_spec orig 18#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i10, hi10, -⟩ := ok_of_spec (Slice.index_usize_spec orig 19#usize (by simp [Slice.length] at hge ⊢; omega))
        simp only [hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, bind_ok]
        let a4 : Std.Array U8 4#usize := Std.Array.make 4#usize [i3, i4, i5, i6]
        let b4 : Std.Array U8 4#usize := Std.Array.make 4#usize [i7, i8, i9, i10]
        exact ⟨some (.V4 a4, .V4 b4), rfl, fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V4 (core.num.U32.from_be_bytes a4) (core.num.U32.from_be_bytes b4),
            by simp [TcpEffect.network_of_eq, lift]⟩⟩

variable {M Bf Rn Rw Ow : Type}

theorem find_for_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for mem s net sp dp = ok none := by
  refine (TcpLayerFindFor.find_for_effect _ _ _ _ _).mpr ⟨n, hcl.1, .none fun j hj => ?_⟩
  obtain ⟨o, _, ho, -⟩ := hRows.1 s.rows j
  cases o with
  | none => exact Or.inl ⟨ho, rfl⟩
  | some row =>
    have hst := (hcl.2 j row hj ho).1
    exact Or.inr ⟨row, ho, by simp only [TcpEffect.matches_peer_eq, TcpEffect.matches_peer_early_eq]; simp [hst]⟩

theorem connection_loop_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Rw) (n : Usize) (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t)
    (ends : conn.Ends) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      Tcp.connection_loop mem t ends n at' = ok none
  | _, at', _ => by
    refine (TcpEffect.connection_loop_effect mem t ends n at' none).mpr (.none (all := ?_))
    intro i _ below
    obtain ⟨row, _, read, _⟩ := hRows.left t i
    cases row with
    | none => exact .empty (read := read)
    | some row =>
      have hst := (hcl.2 i row below read).1
      have matched : matches_row row ends = ok .No := by
        simp only [TcpEffect.matches_row_eq]; simp [hst]
      exact .other (read := read) (matched := matched) (different := by intro impossible; cases impossible)

theorem choose_len_loop1_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (n start : Usize) (now : U64) (hs : start.val < n.val) :
    ∀ (k : Nat) (s : Tcp M Bf Rn Rw Ow) (at' : Usize),
      at'.val < n.val →
      TcpEffect.Tcp.chooseLenRem n start at' ≤ k →
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows →
      ∃ t', TcpEffect.Tcp.chooseLenWalk₁ mem now s n start at' =
          ok (none, { s with rows := t', prepared := .Nothing }) ∧
        ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t'
  | 0, _, at', ha, hk, _ => by
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | k + 1, s, at', ha, hk, hcl => by
    rw [TcpEffect.Tcp.choose_len_loop1_eq _ _ _ _ _ _ hs ha]
    obtain ⟨t1, hoff, hcl1⟩ := offer_closed hRows s n at' now hcl ha
    rw [hoff, bind_ok]
    simp only [uncurry]
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
      (by have := n.hBounds; simp; scalar_tac))
    rw [hat1, bind_ok]
    have hat1v' : at1.val = at'.val + 1 := by simpa using hat1v
    let at2 : Usize := if at1 = n then 0#usize else at1
    have hat2_eq : (if at1 = n then ok 0#usize else ok at1) = ok at2 := by
      dsimp [at2]; split <;> rfl
    rw [hat2_eq, bind_ok]
    obtain ⟨hat2_lt, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v' hat2_eq
    by_cases hdone : at2 = start
    · simp only [hdone, ↓reduceIte]
      exact ⟨t1, rfl, hcl1⟩
    · simp only [hdone, ↓reduceIte]
      obtain ⟨t2, hloop, hcl2⟩ := choose_len_loop1_closed hRows n start now hs k { s with rows := t1 }
        at2 hat2_lt (by have := hrem hdone; omega) hcl1
      exact ⟨t2, hloop, hcl2⟩

theorem choose_len_loop1_closed_or_empty {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (n : Usize) (now : U64) (s : Tcp M Bf Rn Rw Ow)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows) :
    ∃ t', (if n > 0#usize then do
        let start ← if s.turn < n then ok s.turn else ok 0#usize
        TcpEffect.Tcp.chooseLenWalk₁ mem now s n start start
      else ok (none, { s with prepared := .Nothing })) =
        ok (none, { s with rows := t', prepared := .Nothing }) ∧
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t' := by
  by_cases hpos : n > 0#usize
  · simp only [hpos, ↓reduceIte]
    let start : Usize := if s.turn < n then s.turn else 0#usize
    have hstart_eq : (if s.turn < n then ok s.turn else ok 0#usize) = ok start := by
      dsimp [start]; split <;> rfl
    have hslt : start.val < n.val := TcpEffect.Tcp.chooseLenStart_lt hpos hstart_eq
    obtain ⟨t', hloop, hcl'⟩ := choose_len_loop1_closed hRows n start now hslt n.val s start
      hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl
    exact ⟨t', by rw [hstart_eq, bind_ok, hloop], hcl'⟩
  · simp only [hpos, ↓reduceIte]
    exact ⟨s.rows, rfl, hcl⟩

theorem earliest_loop_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      TcpLayerHostWalks.walk mem s n seq.FAR at' =
          ok seq.FAR
  | 0, at', hk => by
    unfold TcpLayerHostWalks.walk
    rw [TcpEffect.Tcp.earliest_loop_eq]
    have hge : ¬ at' < n := fun h => by have : at'.val < n.val := h; omega
    simp only [hge, ↓reduceIte]
    obtain ⟨half, hhalf, -⟩ := UScalar.div_spec seq.FAR (y := 2#u64) (by decide)
    rw [hhalf, bind_ok]
    split
    · simp only [TcpEffect.Tcp.earliest_near_max_eq]
      rw [hcl.1, bind_ok]
      exact earliest_near_max_loop_closed hRows s.rows n hcl n.val 0#usize (by simp)
    · rfl
  | k + 1, at', hk => by
    unfold TcpLayerHostWalks.walk
    rw [TcpEffect.Tcp.earliest_loop_eq]
    by_cases hlt : at' < n
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < n.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 s.rows at'
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        exact earliest_loop_closed hRows s n hcl k at1 (by simp at hat1v; omega)
      | some row =>
        dsimp only
        obtain ⟨-, howes, hwake⟩ := hcl.2 at' row hat ho
        simp only [howes, Bool.false_eq_true, ↓reduceIte, hwake, lt_irrefl, bind_ok, hat1]
        exact earliest_loop_closed hRows s n hcl k at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]
      obtain ⟨half, hhalf, -⟩ := UScalar.div_spec seq.FAR (y := 2#u64) (by decide)
      rw [hhalf, bind_ok]
      split
      · simp only [TcpEffect.Tcp.earliest_near_max_eq]
        rw [hcl.1, bind_ok]
        exact earliest_near_max_loop_closed hRows s.rows n hcl n.val 0#usize (by simp)
      · rfl

theorem choose_rows_cold_loop_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (n : Usize) (now : U64) :
    ∀ (k : Nat) (s : Tcp M Bf Rn Rw Ow) (at' seen : Usize),
      n.val - seen.val ≤ k →
      (seen.val < n.val → at'.val < n.val) →
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows →
      ∃ t', Tcp.choose_rows_cold_loop mem s now n at' seen =
          ok (none, { s with rows := t' }) ∧
        ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t'
  | 0, s, at', seen, hk, _, hcl => by
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq]
    have hge : ¬ seen < n := fun h => by have : seen.val < n.val := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨s.rows, rfl, hcl⟩
  | k + 1, s, at', seen, hk, hat, hcl => by
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq]
    by_cases hlt : seen < n
    · simp only [hlt, ↓reduceIte]
      have hs_lt : seen.val < n.val := hlt
      have ha_lt : at'.val < n.val := hat hs_lt
      obtain ⟨t1, hoff, hcl1⟩ := offer_closed hRows s n at' now hcl ha_lt
      rw [hoff, bind_ok]
      simp only [uncurry]
      obtain ⟨seen1, hseen1, hseen1v⟩ := ok_of_spec (UScalar.add_spec (x := seen) (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      rw [hseen1, bind_ok, hat1, bind_ok]
      by_cases heq : at1 = n
      · simp only [heq, ↓reduceIte]
        obtain ⟨t2, hloop, hcl2⟩ := choose_rows_cold_loop_closed hRows n now k { s with rows := t1 }
          0#usize seen1 (by simp at hseen1v; omega) (fun _ => by simp; omega) hcl1
        exact ⟨t2, hloop, hcl2⟩
      · simp only [heq, ↓reduceIte]
        have hat1_lt : at1.val < n.val := by
          have : at1.val ≠ n.val := fun e => heq (UScalar.eq_of_val_eq e)
          simp at hat1v; omega
        obtain ⟨t2, hloop, hcl2⟩ := choose_rows_cold_loop_closed hRows n now k { s with rows := t1 }
          at1 seen1 (by simp at hseen1v; omega) (fun _ => hat1_lt) hcl1
        exact ⟨t2, hloop, hcl2⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨s.rows, rfl, hcl⟩

private theorem earliest_deferred_loop_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (fm1 : U64) (s : Tcp M Bf Rn Rw Ow) (floor : U64) (rf : Bool) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (hpos : s.owed_len > 0#usize) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      TcpLayerHostWalks.dwalk mem s fm1 false floor rf n seq.FAR at' = ok fm1
  | 0, at', hk => by
    unfold TcpLayerHostWalks.dwalk
    rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
    have hge : ¬ at' < n := fun h => by have : at'.val < n.val := h; omega
    simp only [hge, ↓reduceIte, hpos, decide_true, Bool.true_and]
  | k + 1, at', hk => by
    unfold TcpLayerHostWalks.dwalk
    rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
    by_cases hlt : at' < n
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < n.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 s.rows at'
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        exact earliest_deferred_loop_closed hRows fm1 s floor rf n hcl hpos k at1
          (by simp at hat1v; omega)
      | some row =>
        dsimp only
        obtain ⟨-, howes, hwake⟩ := hcl.2 at' row hat ho
        simp only [Bool.false_eq_true, ↓reduceIte, howes, hwake, lt_irrefl, bind_ok, hat1]
        exact earliest_deferred_loop_closed hRows fm1 s floor rf n hcl hpos k at1
          (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte, hpos, decide_true, Bool.true_and]

theorem earliest_deferred_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (hpos : s.owed_len > 0#usize)
    (hdm : s.deferred_mask = DEFERRED_OWED)
    (sl : Slice Owed) (hsl : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl) :
    ∃ w, Tcp.earliest_deferred mem s = ok w ∧
      (s.clock = s.deferred_at → w.val = seq.FAR.val - 1) := by
  simp only [TcpEffect.Tcp.earliest_deferred_eq]
  have hmor : (DEFERRED_OWED &&& DEFERRED_ROWS) = 0#u8 := by
    rewrite [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide
  have hsub : 1 ≤ seq.FAR.val := by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]
  obtain ⟨fm1, hfm1, hfm1v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64) hsub)
  have hfl : ∃ fl, (if s.deferred_at < fm1 then s.deferred_at + 1#u64 else ok fm1) = ok fl := by
    by_cases hlt : s.deferred_at < fm1
    · simp only [hlt, ↓reduceIte]
      have hle : s.deferred_at.val + 1 ≤ UScalar.max .U64 := by
        have h1 : s.deferred_at.val < fm1.val := hlt
        have h2 := fm1.hBounds
        scalar_tac
      obtain ⟨fl, hfl, -⟩ := ok_of_spec (UScalar.add_spec (x := s.deferred_at) (y := 1#u64) hle)
      exact ⟨fl, hfl⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨fm1, rfl⟩
  obtain ⟨fl, hfl⟩ := hfl
  by_cases hclk : s.clock = s.deferred_at
  · refine ⟨fm1, ?_, fun _ => by rw [hfm1v.1]; simp⟩
    have hbne : (s.clock != s.deferred_at) = false := by simp [hclk]
    simp only [hdm, hmor, lift, bind_ok, hfm1, hfl, hsl, hcl.1, bne_self_eq_false, hbne, Bool.false_eq_true, ↓reduceIte]
    have heq := earliest_deferred_loop_closed hRows fm1 s fl (s.owed_len < Slice.len sl) n hcl hpos n.val 0#usize (by simp)
    simpa [hdm, TcpLayerHostWalks.dwalk] using heq
  · refine ⟨0#u64, ?_, fun h => absurd h hclk⟩
    have hbne : (s.clock != s.deferred_at) = true := by simp [hclk]
    simp only [hdm, hmor, lift, bind_ok, hfm1, hfl, hcl.1, bne_self_eq_false, hbne, ↓reduceIte]

def owedSentSeg (o : Owed) : TcpProtoSpec.Segment :=
  TcpProtoSpec.WireRoundTrip.sent (netOf o.ends.network) (owedBaseSeg o)

def owedBytes (o : Owed) : TcpProtoSpec.Bytes :=
  TcpProtoSpec.WireRoundTrip.encode (netOf o.ends.network) (owedBaseSeg o)

theorem owedBytes_len (o : Owed) : (owedBytes o).length = (owedLen o).val := by
  cases hts : o.ts_present <;>
    simp [owedBytes, owedBaseSeg, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN,
      TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.headerBytes,
      TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
      TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4]

theorem owed_write_spec (o : Owed) (out : Slice U8) (hout : out.length = (owedLen o).val) :
    ∃ out' : Slice U8,
      fictionet_proto_tcp.segment.write o.ends.network
        { source_port := o.ends.local_port
          destination_port := o.ends.remote_port
          sequence := o.seq
          acknowledgment := o.ack
          flags := o.flags
          window := 0#u16
          urgent := 0#u16
          options :=
            { mss := none, window_scale := none,
              timestamps := if o.ts_present then some { value := o.ts_val, echo := o.ts_ecr } else none,
              sack_permitted := .No,
              sack := Std.Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
              sack_len := 0#u8 } }
        (Std.Array.empty U8).to_slice (owedLen o) out =
          ok (true, out') ∧
      out'.length = (owedLen o).val ∧
      (octsN out'.val) = owedBytes o ∧
      TcpProtoSpec.Encodes (netOf o.ends.network) (owedSentSeg o) (owedBytes o) := by
  let outgoing : fictionet_proto_tcp.segment.Outgoing :=
    { source_port := o.ends.local_port
      destination_port := o.ends.remote_port
      sequence := o.seq
      acknowledgment := o.ack
      flags := o.flags
      window := 0#u16
      urgent := 0#u16
      options :=
        { mss := none, window_scale := none,
          timestamps := if o.ts_present then some { value := o.ts_val, echo := o.ts_ecr } else none,
          sack_permitted := .No,
          sack := Std.Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
          sack_len := 0#u8 } }
  have hemp : (octsN ((Std.Array.empty U8).to_slice).val) = TcpProtoSpec.WireRoundTrip.optionBytes [] := by
    simp [Std.Array.empty, TcpProtoSpec.WireRoundTrip.optionBytes]
  obtain ⟨⟨b, out'⟩, hw, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
    (Std.Array.empty U8).to_slice (owedLen o) out [] hemp
    (fun _ hx => by simp at hx)
  have hnet_eq : (match o.ends.network with
      | .V4 s d => TcpProtoSpec.Network.ipv4 s.bv d.bv
      | .V6 s d => TcpProtoSpec.Network.ipv6 s.bv d.bv) = netOf o.ends.network := by
    cases o.ends.network <;> rfl
  have hdrop : out.val.drop (owedLen o).val = [] := by
    rw [List.drop_eq_nil_iff]; exact Nat.le_of_eq hout
  rw [hdrop] at hm
  cases hts : o.ts_present <;> cases b with
  | false =>
    exfalso
    simp only [outgoing, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN,
      List.nil_append, List.append_nil, List.map_nil, List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hm hout ⊢
    apply hm.2
    refine ⟨by omega, by decide, ?_, ?_, ?_⟩
    · exact ⟨fun x hx => by simp at hx; try (subst hx; trivial),
        by simp [TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
          TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4]⟩
    · simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
        TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
        TcpProtoSpec.WireRoundTrip.be4]
    · cases o.ends.network <;>
        simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4, TcpProtoSpec.maxSegmentLen]
  | true =>
    simp only [outgoing, owedLen, hts, List.nil_append, List.append_nil, List.map_nil, Nat.lt_irrefl,
      ↓reduceIte, hnet_eq] at hm
    obtain ⟨-, henc_eq, henc⟩ := hm
    have henc_eq' : (octsN out'.val) = owedBytes o := by
      cases hnet : o.ends.network <;> simp only [hnet] at henc_eq <;>
        simpa [owedBytes, owedBaseSeg, hts, netOf, hnet] using henc_eq
    have henc' : TcpProtoSpec.Encodes (netOf o.ends.network) (owedSentSeg o) (owedBytes o) := by
      rw [← henc_eq']
      cases hnet : o.ends.network <;> simp only [hnet] at henc <;>
        simpa [owedSentSeg, owedBaseSeg, hts, netOf, hnet] using henc
    have hlen' : out'.length = (owedLen o).val := by
      have h1 : (octsN out'.val).length = out'.length := by simp [Slice.length]
      rw [← h1, henc_eq']
      exact owedBytes_len o
    exact ⟨out', by simpa [outgoing, owedLen, hts] using hw, by simpa [owedLen, hts] using hlen', henc_eq', henc'⟩

theorem owed_encodes (o : Owed) :
    TcpProtoSpec.Encodes (netOf o.ends.network) (owedSentSeg o) (owedBytes o) := by
  have hle40 : (owedLen o).val ≤ 40 := by
    cases hts : o.ts_present <;> simp [owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN]
  let buf : Slice U8 := Slice.from (List.replicate (owedLen o).val 0#u8)
    (by rw [List.length_replicate]; have := usize_max_ge_40; omega)
  have hlen : buf.length = (owedLen o).val := by simp [buf, Slice.length]
  obtain ⟨_, _, _, _, h⟩ := owed_write_spec o buf hlen
  exact h

structure QueueMatch {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (cap : Nat) (s : Tcp M Bf Rn Rw Ow) (q : List TcpProtoSpec.HostCalls.QueuedReply) : Prop where
  cap_eq : (lw.view s.owed).length = cap
  cap_pos : 0 < cap
  cap_add : cap + cap ≤ Usize.max
  start_lt : s.owed_start.val < cap
  len_le : s.owed_len.val ≤ cap
  q_len : q.length = s.owed_len.val
  entry : ∀ (k : Nat) (hk : k < q.length),
    let idx := (s.owed_start.val + k) % cap
    let o := (lw.view s.owed).val[idx]'(by show idx < (lw.view s.owed).length; rw [cap_eq]; exact Nat.mod_lt _ cap_pos)
    ∃ a r bs, q[k] = .reply a r bs ∧
      r = owedSentSeg o ∧
      bs = owedBytes o ∧
      a.destination = localAddrOf o.ends.network ∧
      a.source = remoteAddrOf o.ends.network
  /-- Every queued item is a reset: it carries no MSS option (a closed port owes no cookie). -/
  syn_mss : ∀ (k : Nat), k < q.length → ∀ o : Owed,
    (lw.view s.owed).val[(s.owed_start.val + k) % cap]? = some o → o.syn_mss = 0#u16

/-- The frame of `QueueMatch`: it reads only the owed ring, its start and its length. -/
theorem QueueMatch.frame {mem : memory.Memory M Bf Rn Rw Ow}
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {cap : Nat} {s s' : Tcp M Bf Rn Rw Ow} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s q) (owed : s'.owed = s.owed) (start : s'.owed_start = s.owed_start)
    (len : s'.owed_len = s.owed_len) : QueueMatch lw cap s' q := by
  cases s'
  dsimp only at owed start len
  subst owed start len
  exact ⟨hq.cap_eq, hq.cap_pos, hq.cap_add, hq.start_lt, hq.len_le, hq.q_len, hq.entry, hq.syn_mss⟩

/-- The head of a matched queue is a reset item: no MSS option. -/
theorem QueueMatch.head_syn_mss {mem : memory.Memory M Bf Rn Rw Ow}
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s q) (hpos : 0 < q.length) {o : Owed}
    (ho : Slice.index_usize (lw.view s.owed) s.owed_start = ok o) : o.syn_mss = 0#u16 := by
  have hlt : s.owed_start.val < (lw.view s.owed).length := by rw [hq.cap_eq]; exact hq.start_lt
  obtain ⟨o', ho', hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hlt)
  rw [ho] at ho'
  obtain rfl := TcpLayerArrive.ok_inj ho'
  apply hq.syn_mss 0 hpos
  rw [Nat.add_zero, Nat.mod_eq_of_lt hq.start_lt, hov]
  exact List.getElem?_eq_getElem _

theorem owe_none_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s q) (_hlt : s.owed_len.val < cap) (ends : conn.Ends)
    (ts_present : Bool) (ts_val ts_ecr : U32) :
    ∃ s', Tcp.owe_with_ts mem s ends .None 0#u8 none ts_present ts_val ts_ecr = ok s' ∧
      QueueMatch lw cap s' q ∧ s'.rows = s.rows ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = s.deferred_mask := by
  exact ⟨s, (TcpEffect.owe_with_ts_effect mem s ends .None 0#u8 none ts_present ts_val ts_ecr s).mpr
    (.none rfl), hq, rfl, rfl, rfl⟩

theorem take_owed_pop_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {a : TcpProtoSpec.HostForm.Arriving}
    {r : TcpProtoSpec.Segment} {bs : TcpProtoSpec.Bytes}
    {rest : List TcpProtoSpec.HostCalls.QueuedReply}
    (hq : QueueMatch lw cap s (.reply a r bs :: rest)) :
    ∃ (o : Owed) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_owed mem s = ok (o, s') ∧
      r = owedSentSeg o ∧ bs = owedBytes o ∧
      a.destination = localAddrOf o.ends.network ∧ a.source = remoteAddrOf o.ends.network ∧
      QueueMatch lw cap s' rest ∧
      s'.rows = s.rows ∧ s'.reports_owed = s.reports_owed ∧
      s'.deferred_mask = (s.deferred_mask &&& ~~~DEFERRED_OWED) := by
  simp only [TcpEffect.Tcp.take_owed_eq]
  rw [lw.as_ref, bind_ok]
  have hst_lt : s.owed_start.val < (lw.view s.owed).length := by rw [hq.cap_eq]; exact hq.start_lt
  obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hst_lt)
  rw [ho, bind_ok]
  have h1 : s.owed_start.val + 1 ≤ Usize.max := by
    have := hq.start_lt; have := hq.cap_add; omega
  obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := 1#usize) (by rw [usize_max_eq]; simp; omega))
  have hafter : ∃ a1, after s.owed_start (Slice.len (lw.view s.owed)) = ok a1 ∧
      a1.val = (s.owed_start.val + 1) % cap ∧ a1.val < cap := by
    simp only [TcpEffect.after_eq]
    rw [hnext, bind_ok]
    by_cases hlt : next < Slice.len (lw.view s.owed)
    · simp only [hlt, ↓reduceIte]
      have hlt' : next.val < cap := by
        have : next.val < (Slice.len (lw.view s.owed)).val := hlt
        rwa [Slice.len_val, hq.cap_eq] at this
      exact ⟨next, rfl, by rw [Nat.mod_eq_of_lt (by simp at hnextv; omega)]; simp at hnextv; omega, hlt'⟩
    · simp only [hlt, ↓reduceIte]
      have heq : s.owed_start.val + 1 = cap := by
        have : ¬ next.val < (Slice.len (lw.view s.owed)).val := hlt
        rw [Slice.len_val, hq.cap_eq] at this
        have := hq.start_lt; simp at hnextv; omega
      exact ⟨0#usize, rfl, by simp [heq], hq.cap_pos⟩
  obtain ⟨a1, ha1, ha1m, ha1_lt⟩ := hafter
  have hpos : 0 < s.owed_len.val := by have := hq.q_len; simp at this; omega
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := s.owed_len) (y := 1#usize) (by simp; omega))
  rw [ha1, bind_ok, hd, bind_ok]
  simp only [lift, bind_ok]
  have h0 := hq.entry 0 (by simp)
  have hmod0 : (s.owed_start.val + 0) % cap = s.owed_start.val := by
    simp [Nat.mod_eq_of_lt hq.start_lt]
  simp only [List.getElem_cons_zero, hmod0] at h0
  rw [← hov] at h0
  obtain ⟨a', r', bs', hq0, h01, h02, h03, h04⟩ := h0
  cases hq0
  have hqm : ∀ dat, QueueMatch lw cap
      { s with owed_start := a1, owed_len := d,
               deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED, deferred_at := dat } rest := fun dat =>
    { cap_eq := hq.cap_eq
      cap_pos := hq.cap_pos
      cap_add := hq.cap_add
      start_lt := ha1_lt
      len_le := by dsimp only; have := hq.len_le; simp at hdv; omega
      q_len := by dsimp only; have := hq.q_len; simp at this hdv; omega
      entry := fun k hk => by
        have hk1 : k + 1 < (.reply a r bs :: rest).length := by simp; omega
        have hmodk : (a1.val + k) % cap = (s.owed_start.val + (k + 1)) % cap := by
          rw [ha1m, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
        have he := hq.entry (k + 1) hk1
        simp only [List.getElem_cons_succ, ← hmodk] at he
        exact he
      syn_mss := fun k hk o got => by
        have hk1 : k + 1 < (.reply a r bs :: rest).length := by simp; omega
        have hmodk : (a1.val + k) % cap = (s.owed_start.val + (k + 1)) % cap := by
          rw [ha1m, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
        exact hq.syn_mss (k + 1) hk1 o (by rw [← hmodk]; exact got) }
  split
  · exact ⟨o, _, rfl, h01, h02, h03, h04, hqm seq.FAR, rfl, rfl, rfl⟩
  · exact ⟨o, _, rfl, h01, h02, h03, h04, hqm s.deferred_at, rfl, rfl, rfl⟩

end TcpLayerTop
