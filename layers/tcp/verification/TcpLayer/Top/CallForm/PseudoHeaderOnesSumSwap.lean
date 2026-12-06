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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Step.Host.PadsNothing
import TcpLayer.Effect.Alive.IdleOn
import DatagramsInterface.Effect.DatagramDatagram
import DatagramsInterface.Lemmas.Read

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

/-! # The TCP layer in the call form

The top theorems of `layers/tcp` against `rfc/tcp` (`TcpProtoSpec.HostCalls.form`)
in the call form (`Machines.Calls.MeetsRfc`):

* `pads_nothing`: TCP's `header` asks for no padding (`Machines.Calls.PadsNothing`),
  which the whole-stack joins require of every layer above the link.
* `tcp_meets_rfc`: the translated TCP layer (`FictionetLayerTcp`) meets
  `TcpProtoSpec.HostCalls.form` in the call form (`Machines.Calls.MeetsRfc`) with
  bound `TcpProtoSpec.maxIpPayload`, from any valid initial state `s₀` with empty owed-reset queue
  and closed rows, for every lawful owed-reset arena and rows store.

Every map between the translated layer's items and `rfc/tcp`'s is expressed
through scoped notations so the elaborated statements of `pads_nothing` and
`tcp_meets_rfc` name zero package-local constants. -/

/-! ## Padding -/

variable {M Bf Rn Rw Ow : Type}

/-- TCP pads nothing: its `header` answers no header, so no least length. -/
theorem pads_nothing (mem : memory.Memory M Bf Rn Rw Ow) :
    PadsNothing
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem)
      (fun _ => True) :=
  TcpLayerHost.pads_nothing mem

/-! ## Statement notations

Every conversion between the layer's translated types and `rfc/tcp`'s types is
defined as a scoped notation so that no constant from `layers/tcp/verification/`
appears in the elaborated type of `tcp_meets_rfc`. -/

set_option quotPrecheck false in
scoped notation:max "octsN " l:max =>
  (List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l)

set_option quotPrecheck false in
scoped notation:max "toAddrN " a:max =>
  (match (generalizing := false) a with
    | fictionet_core.addresses.Address.V4 x =>
        AddressesRoutes.Address.v4 (UScalar.bv (core.num.U32.from_be_bytes x))
    | fictionet_core.addresses.Address.V6 x =>
        AddressesRoutes.Address.v6 (UScalar.bv (core.num.U128.from_be_bytes x)) :
    AddressesRoutes.Address)

set_option quotPrecheck false in
scoped notation:max "ipRefusalN " f:max =>
  (match (generalizing := false) f with
    | fictionet_interface_datagrams.SendRefusal.Arguments =>
        StackBoundary.SendRefusal.arguments
    | fictionet_interface_datagrams.SendRefusal.NoRoute =>
        StackBoundary.SendRefusal.noRoute
    | fictionet_interface_datagrams.SendRefusal.TooLarge =>
        StackBoundary.SendRefusal.tooLarge
    | fictionet_interface_datagrams.SendRefusal.LocalNetwork =>
        StackBoundary.SendRefusal.localNetwork)

set_option quotPrecheck false in
scoped notation:max "tcpBackN" =>
  (fun (pu : fictionet_interface_datagrams.PortUnreachable
         (fictionet_interface_datagrams.Datagram (Slice U8)))
       (b : fictionet_interface_datagrams.Up
         (fictionet_interface_datagrams.Datagram (Slice U8))
         (fictionet_interface_datagrams.Errored (Slice U8))) =>
    ∃ proto, b = fictionet_interface_datagrams.Up.Upward
      (fictionet_interface_datagrams.Upward.Transport proto pu.datagram))

set_option quotPrecheck false in
scoped notation:max "lawfulOwedN " mem:max =>
  (∃ view : _ → Slice Owed,
    (∀ o, (memory.Memory.coreconvertAsRefSelf_OwedSliceOwedInst mem).as_ref o = ok (view o)) ∧
    (∀ o, ∃ back, (memory.Memory.coreconvertAsMutSelf_OwedSliceOwedInst mem).as_mut o =
        ok (view o, back) ∧
      ∀ x : Slice Owed, x.length = (view o).length → view (back x) = x))

set_option quotPrecheck false in
scoped notation:max "rowsOkN " r:max =>
  ((∀ t i, ∃ o back, fictionet_core.layer.Rows.row r t i = ok o ∧
      fictionet_core.layer.Rows.row_mut r t i = ok (o, back)) ∧
   (∀ t i s back, fictionet_core.layer.Rows.row_mut r t i = ok (some s, back) → ∀ s',
      fictionet_core.layer.Rows.count r (back (some s')) = fictionet_core.layer.Rows.count r t ∧
      ∀ j, fictionet_core.layer.Rows.row r (back (some s')) j =
        if j = i then ok (some s') else fictionet_core.layer.Rows.row r t j) ∧
   (∀ t n i, fictionet_core.layer.Rows.count r t = ok n → n.val ≤ i.val →
      fictionet_core.layer.Rows.row r t i = ok none) ∧
   (∀ t i back, fictionet_core.layer.Rows.row_mut r t i = ok (none, back) → back none = t))

/-! ## Private proof helpers -/

abbrev Msg := fictionet_interface_datagrams.IcmpMessage
abbrev Bl :=
  fictionet_interface_datagrams.Up
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))
abbrev Ab :=
  fictionet_interface_streams.Notice
    fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError
abbrev Rf :=
  fictionet_interface_datagrams.PortUnreachable
    (fictionet_interface_datagrams.Datagram (Slice U8))
abbrev Ur := fictionet_interface_streams.tcp.TcpError
abbrev Rd := fictionet_interface_datagrams.IpSend U32 Unit
abbrev Nr := fictionet_interface_datagrams.SendRefusal

def netSwap : TcpProtoSpec.Network → TcpProtoSpec.Network
  | .ipv4 s d => .ipv4 d s
  | .ipv6 s d => .ipv6 d s

/-! ### Checksum & `Received` symmetry under swapping endpoints -/

theorem words16_append_even : ∀ (a b : TcpProtoSpec.Bytes), a.length % 2 = 0 →
    TcpProtoSpec.words16 (a ++ b) = TcpProtoSpec.words16 a ++ TcpProtoSpec.words16 b
  | [], b, _ => by simp [TcpProtoSpec.words16]
  | [_], _, h => by simp at h
  | x :: y :: rest, b, h => by
    simp only [List.cons_append, TcpProtoSpec.words16]
    congr 1
    exact words16_append_even rest b (by simp at h; omega)

private theorem beBytes_length : ∀ (n x : Nat), (TcpProtoSpec.beBytes n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [TcpProtoSpec.beBytes, beBytes_length n]

private theorem onesAdd_lt {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    TcpProtoSpec.onesAdd a b < 65536 := by
  unfold TcpProtoSpec.onesAdd
  dsimp only
  split <;> omega

private theorem onesAdd_comm (a b : Nat) :
    TcpProtoSpec.onesAdd a b = TcpProtoSpec.onesAdd b a := by
  unfold TcpProtoSpec.onesAdd
  simp only [Nat.add_comm]

private theorem onesAdd_assoc {a b c : Nat} (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) :
    TcpProtoSpec.onesAdd (TcpProtoSpec.onesAdd a b) c =
      TcpProtoSpec.onesAdd a (TcpProtoSpec.onesAdd b c) := by
  unfold TcpProtoSpec.onesAdd
  dsimp only
  split <;> split <;> split <;> split <;> omega

private theorem onesAdd_zero_left {a : Nat} (ha : a < 65536) :
    TcpProtoSpec.onesAdd 0 a = a := by
  unfold TcpProtoSpec.onesAdd
  simp [ha]

theorem words16_lt : ∀ (bs : TcpProtoSpec.Bytes) (w : Nat),
    w ∈ TcpProtoSpec.words16 bs → w < 65536
  | [], _, h => by simp [TcpProtoSpec.words16] at h
  | [x], w, h => by
    simp only [TcpProtoSpec.words16, List.mem_singleton] at h
    subst h
    have := x.toNat_lt
    omega
  | x :: y :: rest, w, h => by
    simp only [TcpProtoSpec.words16, List.mem_cons] at h
    rcases h with rfl | hr
    · have := x.toNat_lt; have := y.toNat_lt; omega
    · exact words16_lt rest w hr

private theorem foldl_onesAdd_lt : ∀ (ws : List Nat) (acc : Nat),
    acc < 65536 → (∀ w ∈ ws, w < 65536) → ws.foldl TcpProtoSpec.onesAdd acc < 65536
  | [], _, ha, _ => ha
  | w :: ws, _, ha, hws =>
    foldl_onesAdd_lt ws _ (onesAdd_lt ha (hws w List.mem_cons_self))
      (fun x hx => hws x (List.mem_cons_of_mem _ hx))

private theorem foldl_onesAdd_init : ∀ (ws : List Nat) (acc : Nat),
    acc < 65536 → (∀ w ∈ ws, w < 65536) →
    ws.foldl TcpProtoSpec.onesAdd acc = TcpProtoSpec.onesAdd acc (ws.foldl TcpProtoSpec.onesAdd 0)
  | [], acc, ha, _ => by
    simp only [List.foldl_nil]
    rw [onesAdd_comm, onesAdd_zero_left ha]
  | w :: ws, acc, ha, hws => by
    have hw := hws w List.mem_cons_self
    have hrest : ∀ x ∈ ws, x < 65536 := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    rw [foldl_onesAdd_init ws (TcpProtoSpec.onesAdd acc w) (onesAdd_lt ha hw) hrest,
      foldl_onesAdd_init ws (TcpProtoSpec.onesAdd 0 w) (onesAdd_lt (by omega) hw) hrest,
      onesAdd_zero_left hw,
      onesAdd_assoc ha hw (foldl_onesAdd_lt ws 0 (by omega) hrest)]

theorem onesSum_append (xs ys : List Nat) (hxs : ∀ w ∈ xs, w < 65536)
    (hys : ∀ w ∈ ys, w < 65536) :
    TcpProtoSpec.onesSum (xs ++ ys) =
      TcpProtoSpec.onesAdd (TcpProtoSpec.onesSum xs) (TcpProtoSpec.onesSum ys) := by
  unfold TcpProtoSpec.onesSum
  rw [List.foldl_append]
  exact foldl_onesAdd_init ys _ (foldl_onesAdd_lt xs 0 (by omega) hxs) hys

private theorem onesSum_lt (ws : List Nat) (hws : ∀ w ∈ ws, w < 65536) :
    TcpProtoSpec.onesSum ws < 65536 :=
  foldl_onesAdd_lt ws 0 (by omega) hws

theorem pseudoHeader_onesSum_swap (net : TcpProtoSpec.Network) (len : Nat) :
    TcpProtoSpec.onesSum (TcpProtoSpec.words16 (TcpProtoSpec.pseudoHeader (netSwap net) len)) =
      TcpProtoSpec.onesSum (TcpProtoSpec.words16 (TcpProtoSpec.pseudoHeader net len)) := by
  cases net with
  | ipv4 s d =>
    simp only [netSwap, TcpProtoSpec.pseudoHeader, List.append_assoc]
    have h4s : (TcpProtoSpec.beBytes 4 s.toNat).length % 2 = 0 := by simp [beBytes_length]
    have h4d : (TcpProtoSpec.beBytes 4 d.toNat).length % 2 = 0 := by simp [beBytes_length]
    rw [words16_append_even _ _ h4d, words16_append_even _ _ h4s,
      words16_append_even _ _ h4s, words16_append_even _ _ h4d]
    rw [onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _),
      onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _)]
    have h1 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 d.toNat))
    have h2 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 s.toNat))
    have h3 := onesSum_lt _ (words16_lt ([0, TcpProtoSpec.protocolTcp] ++ TcpProtoSpec.beBytes 2 len))
    rw [← onesAdd_assoc h1 h2 h3, ← onesAdd_assoc h2 h1 h3, onesAdd_comm (TcpProtoSpec.onesSum _)]
  | ipv6 s d =>
    simp only [netSwap, TcpProtoSpec.pseudoHeader, List.append_assoc]
    have h16s : (TcpProtoSpec.beBytes 16 s.toNat).length % 2 = 0 := by simp [beBytes_length]
    have h16d : (TcpProtoSpec.beBytes 16 d.toNat).length % 2 = 0 := by simp [beBytes_length]
    rw [words16_append_even _ _ h16d, words16_append_even _ _ h16s,
      words16_append_even _ _ h16s, words16_append_even _ _ h16d]
    rw [onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _),
      onesSum_append _ _ (words16_lt _) (fun w hw => by
        rw [List.mem_append] at hw; rcases hw with h | h <;> exact words16_lt _ _ h),
      onesSum_append _ _ (words16_lt _) (words16_lt _)]
    have h1 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 16 d.toNat))
    have h2 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 16 s.toNat))
    have h3 := onesSum_lt _ (words16_lt (TcpProtoSpec.beBytes 4 len ++ [0, 0, 0, TcpProtoSpec.protocolTcp]))
    rw [← onesAdd_assoc h1 h2 h3, ← onesAdd_assoc h2 h1 h3, onesAdd_comm (TcpProtoSpec.onesSum _)]

theorem pseudoHeader_even (net : TcpProtoSpec.Network) (len : Nat) :
    (TcpProtoSpec.pseudoHeader net len).length % 2 = 0 := by
  cases net <;> simp [TcpProtoSpec.pseudoHeader, beBytes_length]

theorem maxSegmentLen_swap (net : TcpProtoSpec.Network) :
    TcpProtoSpec.maxSegmentLen (netSwap net) = TcpProtoSpec.maxSegmentLen net := by
  cases net <;> rfl

/-! ### Totality of datagram and ICMP slice helpers -/

theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
  rw [Usize.max_def]
  simp only [UScalar.max]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h]

theorem usize_max_ge_40 : 40 ≤ Usize.max := by
  rw [Usize.max_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]

theorem u32_from_be_bv (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).bv =
      BitVec.ofNat 32 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem u128_from_be_bv (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).bv =
      BitVec.ofNat 128 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem dg_datagram_ok (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ s, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok s ∧
      s.val = if d.start.val ≤ d.end.val ∧ d.end.val ≤ d.packet.val.length then
        d.packet.val.slice d.start.val d.end.val else [] := by
  refine ⟨DatagramsEffect.withinSlice d.packet (UScalar.cast .Usize d.start)
      (UScalar.cast .Usize d.end), DatagramsEffect.datagram_datagram_eq d, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem ce_of_ok (network : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ b, ce_of network d = ok b := by
  unfold ce_of
  by_cases hlt : Slice.len d.packet < 2#usize
  · simp only [hlt, ↓reduceIte]; exact ⟨false, rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ≤ d.packet.val.length := by
      have : ¬ (Slice.len d.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    cases network with
    | V4 _ _ =>
      obtain ⟨tos, htos, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      rw [htos, bind_ok]
      simp only [lift, bind_ok]
      exact ⟨_, rfl⟩
    | V6 _ _ =>
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 0#usize (by simp [Slice.length]; omega))
      obtain ⟨i3, hi3, -⟩ := ok_of_spec
        (U8.ShiftLeft_IScalar_spec (i1 &&& 15#u8) 4#i32 (by decide) (by decide))
      obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i4 4#i32 (by decide) (by decide))
      rw [hi1, bind_ok]
      simp only [lift, bind_ok]
      rw [hi3, bind_ok, hi4, bind_ok, hi5, bind_ok]
      exact ⟨_, rfl⟩

theorem quoted_ends_loop_ok (orig : Slice U8) (h40 : 40 ≤ orig.length) :
    ∀ (k : Nat) (s d : Std.Array U8 16#usize) (at' : Usize), 16 - at'.val ≤ k →
      ∃ res, quoted_ends_loop orig s d at' = ok res
  | 0, s, d, at', hk => by
    unfold quoted_ends_loop
    have hge : ¬ at' < 16#usize := by intro h; have : at'.val < 16 := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨(s, d), rfl⟩
  | k + 1, s, d, at', hk => by
    unfold quoted_ends_loop
    have hm := usize_max_ge_40
    by_cases hlt : at' < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < 16 := hlt
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := at') (by rw [usize_max_eq]; simp; omega))
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (Slice.index_usize_spec orig i (by simp at hiv; omega))
      obtain ⟨a, ha, -⟩ := ok_of_spec (Std.Array.update_spec s at' i1 (by simpa using hat))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := 24#usize) (y := at') (by rw [usize_max_eq]; simp; omega))
      obtain ⟨i3, hi3, -⟩ := ok_of_spec (Slice.index_usize_spec orig i2 (by simp at hi2v; omega))
      obtain ⟨a1, ha1, -⟩ := ok_of_spec (Std.Array.update_spec d at' i3 (by simpa using hat))
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by rw [usize_max_eq]; simp; omega))
      simp only [hi, hi1, ha, hi2, hi3, ha1, hat1, bind_ok]
      exact quoted_ends_loop_ok orig h40 k a a1 at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]
      exact ⟨(s, d), rfl⟩

/-! ### All-closed rows invariants -/

def RowsLaw {Rw Bf Rn : Type} (r : fictionet_core.layer.Rows Rw (conn.Conn Bf Rn)) : Prop :=
  rowsOkN r

def ClosedRows {Rw Bf Rn : Type} (r : fictionet_core.layer.Rows Rw (conn.Conn Bf Rn))
    (n : Usize) (t : Rw) : Prop :=
  r.count t = ok n ∧
  ∀ i row, i.val < n.val → r.row t i = ok (some row) →
    row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = seq.FAR

theorem offer_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n at' : Usize) (now : U64)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (hat : at'.val < n.val) :
    ∃ t', Tcp.offer mem s at' now = ok (none, { s with rows := t' }) ∧
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t' := by
  unfold Tcp.offer
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read]
  obtain ⟨o, back, ho, hmut⟩ := hRows.1 s.rows at'
  rw [hmut, bind_ok]
  simp only [uncurry]
  cases o with
  | none =>
    have hb := hRows.2.2.2 s.rows at' back hmut
    rw [hb]
    exact ⟨s.rows, rfl, hcl⟩
  | some row =>
    dsimp only
    obtain ⟨hst, howes, hwake⟩ := hcl.2 at' row hat ho
    simp only [TcpLayerTier1.offerWakeActive, hst, hwake, lt_irrefl, decide_false,
      Bool.and_false, Bool.or_false, ↓reduceIte, bind_ok, uncurry_apply_pair, howes, Bool.false_eq_true]
    obtain ⟨hcnt', hrow'⟩ := hRows.2.1 s.rows at' row back hmut row
    refine ⟨back (some row), rfl, ?_, ?_⟩
    · rw [hcnt', hcl.1]
    · intro j r' hj hr'
      rw [hrow' j] at hr'
      by_cases hji : j = at'
      · subst hji; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr'; subst hr'
        exact ⟨hst, howes, hwake⟩
      · simp only [hji, ↓reduceIte] at hr'
        exact hcl.2 j r' hj hr'

theorem earliest_near_max_loop_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Rw) (n : Usize) (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val ≤ k →
      Tcp.earliest_near_max_loop mem t n at' = ok seq.FAR
  | 0, at', hk => by
    unfold Tcp.earliest_near_max_loop
    have hge : ¬ at' < n := fun h => by have : at'.val < n.val := h; omega
    simp only [hge, ↓reduceIte]
  | k + 1, at', hk => by
    unfold Tcp.earliest_near_max_loop
    by_cases hlt : at' < n
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < n.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 t at'
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by have := n.hBounds; simp; scalar_tac))
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        exact earliest_near_max_loop_closed hRows t n hcl k at1 (by simp at hat1v; omega)
      | some row =>
        dsimp only
        obtain ⟨hst, -, -⟩ := hcl.2 at' row hat ho
        cases hfin : row.incarnation.send.fin <;> cases hidle : row.incarnation.idle <;>
          simpa [hst, hfin, hidle, TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn, hat1] using
            earliest_near_max_loop_closed hRows t n hcl k at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]

def owedLen (o : Owed) : Usize :=
  if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN

theorem fixed_len_add_12 :
    fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (UScalar.add_spec (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize)
    (by rw [usize_max_eq]; have := usize_max_ge_40; simp [fictionet_proto_tcp.segment.FIXED_LEN]; omega))
  have hx32 : x = 32#usize := UScalar.eq_of_val_eq (by simp [fictionet_proto_tcp.segment.FIXED_LEN] at hxv ⊢; exact hxv)
  rw [hx, hx32]

/-! ### Reset encoding and ring-buffer FIFO simulation -/

def owedBaseSeg (o : Owed) : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := UInt16.ofNat o.ends.local_port.val
        dstPort := UInt16.ofNat o.ends.remote_port.val
        seq := UInt32.ofNat o.seq.val
        ack := UInt32.ofNat o.ack.val
        dataOffset := 0
        reserved := 0
        flags := TcpProtoSpec.Flags.ofNat o.flags.val
        window := 0
        checksum := 0
        urgent := 0 }
    options := if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
      else []
    data := [] }

theorem mod_add_ne {cap st k len : Nat} (hst : st < cap)
    (hk : k < len) (hlen : len < cap) :
    (st + k) % cap ≠ (st + len) % cap := by
  intro heq
  have h1 : (st + k) % cap = if st + k < cap then st + k else st + k - cap := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (st + len) % cap = if st + len < cap then st + len else st + len - cap := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at heq
  split at heq <;> split at heq <;> omega

theorem nonDecreasing_snoc {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {e : TcpProtoSpec.HostCalls.CallsEv Msg}
    {t : Nat}
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l)
    (he : e.time = some t)
    (hle : (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg).latest l ≤ t) :
    TcpProtoSpec.HostCalls.NonDecreasing (l ++ [e]) := by
  unfold TcpProtoSpec.HostCalls.NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
  rw [List.mem_singleton] at hb; subst hb
  rw [he] at htb; cases htb
  exact Nat.le_trans
    (TcpProtoSpec.HostCalls.latest_ge_of_mem (cfgOf := cfgOf) (secret := secret)
      (tolPpm := tolPpm) (cfg := cfg) ha hta) hle

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

theorem kept_step {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf)}
    {l es : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {h xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr)}
    (k : Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg) rd l h)
    (hall : (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg).Allowed (l ++ es))
    (hb : es.flatMap TcpProtoSpec.HostCalls.CallsEv.below = tookBelow rd h xs)
    (ha : es.flatMap TcpProtoSpec.HostCalls.CallsEv.above = tookAbove rd h xs)
    (hu : List.Forall₂ rd.up (ups xs) (es.flatMap TcpProtoSpec.HostCalls.CallsEv.up))
    (hd : List.Forall₂ rd.down (downs xs) (es.flatMap TcpProtoSpec.HostCalls.CallsEv.down)) :
    Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg) rd (l ++ es) (h ++ xs) where
  allowed := hall
  below := by
    have kb : l.flatMap TcpProtoSpec.HostCalls.CallsEv.below = tookBelow rd [] h := k.below
    show (l ++ es).flatMap TcpProtoSpec.HostCalls.CallsEv.below = tookBelow rd [] (h ++ xs)
    rw [List.flatMap_append, kb, tookBelow_append, List.nil_append, hb]
  above := by
    have ka : l.flatMap TcpProtoSpec.HostCalls.CallsEv.above = tookAbove rd [] h := k.above
    show (l ++ es).flatMap TcpProtoSpec.HostCalls.CallsEv.above = tookAbove rd [] (h ++ xs)
    rw [List.flatMap_append, ka, tookAbove_append, List.nil_append, ha]
  up := by
    show List.Forall₂ rd.up (ups (h ++ xs)) ((l ++ es).flatMap TcpProtoSpec.HostCalls.CallsEv.up)
    rw [ups_append, List.flatMap_append]
    exact forall₂_append k.up hu
  down := by
    show List.Forall₂ rd.down (downs (h ++ xs)) ((l ++ es).flatMap TcpProtoSpec.HostCalls.CallsEv.down)
    rw [downs_append, List.flatMap_append]
    exact forall₂_append k.down hd

#print axioms pads_nothing
end TcpLayerTop
