import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Lemmas.V6.Send.V6Parameter

/-! # IPv6 reassembly (`v6.held`, `v6.timed_out`, `v6.reassembled`)

This file: `ipv6_rejoin_eq_rebuildEcn6_static`, `noConfusion`, `casesOn`, `V6HeldCarried`, `v6HeldCarried_live`, `v6_reassembled_static_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- What `ipv6.rejoin` writes: the datagram `rebuildEcn6` rebuilds, with the
stored endpoints. -/
structure RejoinStaticPost (unit : Slice U8) (field : Usize) (next ecn : U8) (body : Bytes)
    (z : FictionetSpec.Ip.Host.Zero) (unit1 : Slice U8) : Prop where
  rejoin_ok : fictionet_proto_ip.ipv6.rejoin unit field next ecn = ok (true, unit1)
  length : unit1.length = unit.length
  wire_eq : wire unit1.val = rebuildEcn6 z body ecn.val
  source : source6 (wire unit1.val) = source6 z.header
  destination : destination6 (wire unit1.val) = destination6 z.header
  payload_length : v6PayloadLength (wire unit1.val) = unit1.length - 40

/-- The actual rejoin writer changes header length and ECN fields while
preserving the stored endpoints. It needs no live address admission. -/
theorem ipv6_rejoin_eq_rebuildEcn6_static (unit : Slice U8) (field : Usize) (next ecn : U8)
    (hdrRaw body : Bytes) (z : FictionetSpec.Ip.Host.Zero)
    (hunit : wire unit.val = hdrRaw ++ body)
    (hzh : hdrRaw.set field.val (UInt8.ofNat next.val) = z.header)
    (hfield : field.val = z.nextHeaderField)
    (head40 : 40 ≤ z.header.length)
    (fieldPos : z.nextHeaderField = 6 ∨ (40 ≤ z.nextHeaderField ∧ z.nextHeaderField < z.header.length))
    (hecn : ecn.val < 4)
    (hfit : unit.length - 40 ≤ 65535) :
    ∃ unit1, RejoinStaticPost unit field next ecn body z unit1 := by
  have hhdr_len : hdrRaw.length = z.header.length := by
    have := congrArg List.length hzh; rw [List.length_set] at this; exact this
  have hlen_u : unit.length = z.header.length + body.length := by
    have := congrArg List.length hunit; rw [wire_length, List.length_append, hhdr_len] at this; exact this
  have h40_u : 40 ≤ unit.length := by have := head40; omega
  have hfld_lt_h : field.val < hdrRaw.length := by
    rw [hhdr_len, hfield]; rcases fieldPos with h6 | ⟨_, hlt⟩
    · have := head40; omega
    · exact hlt
  have hfld_lt_u : field.val < unit.length := by omega
  obtain ⟨⟨rb, unit1⟩, hrej, hrb_iff, _, hrb_bytes⟩ := ok_of_spec (Ipv6Write.ipv6_rejoin unit field next ecn)
  have hrb_t : rb = true := hrb_iff.mpr ⟨h40_u, hfit, hfld_lt_u⟩
  subst hrb_t
  have hbytes := hrb_bytes rfl
  dsimp only at hbytes
  have hov1 : overwrite (wire unit.val) field.val [UInt8.ofNat next.val] = z.header ++ body := by
    rw [overwrite_singleton_eq_set _ _ _ (by rw [wire_length]; exact hfld_lt_u), hunit,
      List.set_append_left field.val (UInt8.ofNat next.val) hfld_lt_h, hzh]
  have hov2 : overwrite (z.header ++ body) 4 (natBytes 2 (unit.length - 40)) = rebuild z body := by
    rw [overwrite_nat2_eq_set45 _ _ (by rw [List.length_append]; have := head40; omega)]
    unfold rebuild; simp [hlen_u]
  have hbase_eq : overwrite (overwrite (wire unit.val) field.val [UInt8.ofNat next.val]) 4 (natBytes 2 (unit.length - 40)) =
      rebuild z body := by rw [hov1, hov2]
  have hreb_len : (rebuild z body).length = unit.length := by unfold rebuild; simp [hlen_u]
  have hba1 : byteAt (rebuild z body) 1 = byteAt z.header 1 := by
    unfold rebuild byteAt
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_append_left (by have := head40; omega)]
  have hfull_eq : wire unit1.val = rebuildEcn6 z body ecn.val := by
    unfold wire; rw [hbytes]
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl,
      hbase_eq, overwrite_singleton_eq_set _ _ _ (by omega), hba1, Nat.mod_eq_of_lt hecn]
    rfl
  have hlen1 : unit1.length = unit.length := by
    have := congrArg List.length hfull_eq; rw [wire_length] at this
    unfold rebuildEcn6 at this; rw [List.length_set, hreb_len] at this; exact this
  have hsrc_eq : source6 (wire unit1.val) = source6 z.header := by
    rw [hfull_eq]; unfold rebuildEcn6 rebuild source6 slice
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, List.length_set]; have := head40; omega
    · intro i hi1 hi2
      have hi16 : i < 16 := by simp [List.length_take, List.length_drop] at hi2; omega
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem_set_ne (show (1 : Nat) ≠ 8 + i by omega),
        List.getElem_set_ne (show (5 : Nat) ≠ 8 + i by omega),
        List.getElem_set_ne (show (4 : Nat) ≠ 8 + i by omega),
        List.getElem_append_left (show 8 + i < z.header.length by have := head40; omega)]
  have hdst_eq : destination6 (wire unit1.val) = destination6 z.header := by
    rw [hfull_eq]; unfold rebuildEcn6 rebuild destination6 slice
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, List.length_set]; have := head40; omega
    · intro i hi1 hi2
      have hi16 : i < 16 := by simp [List.length_take, List.length_drop] at hi2; omega
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem_set_ne (show (1 : Nat) ≠ 24 + i by omega),
        List.getElem_set_ne (show (5 : Nat) ≠ 24 + i by omega),
        List.getElem_set_ne (show (4 : Nat) ≠ 24 + i by omega),
        List.getElem_append_left (show 24 + i < z.header.length by have := head40; omega)]
  have hpl1 : v6PayloadLength (wire unit1.val) = unit1.length - 40 := by
    have hb4 : byteAt (wire unit1.val) 4 = (unit.length - 40) / 256 := by
      rw [hfull_eq]; unfold rebuildEcn6 rebuild byteAt
      rw [List.getElem?_set_ne (by decide : 1 ≠ 4), List.getElem?_set_ne (by decide : 5 ≠ 4),
        List.getElem?_set_self (by rw [List.length_append]; have := head40; omega)]
      simp [hlen_u]; omega
    have hb5 : byteAt (wire unit1.val) 5 = (unit.length - 40) % 256 := by
      rw [hfull_eq]; unfold rebuildEcn6 rebuild byteAt
      rw [List.getElem?_set_ne (by decide : 1 ≠ 5),
        List.getElem?_set_self (by rw [List.length_set, List.length_append]; have := head40; omega)]
      simp [hlen_u]
    have hbe : v6PayloadLength (wire unit1.val) = byteAt (wire unit1.val) 4 * 256 + byteAt (wire unit1.val) 5 := by
      unfold v6PayloadLength be16 beNat; rw [show List.range 2 = [0, 1] from rfl]; simp
    rw [hbe, hb4, hb5, hlen1, Nat.mul_comm]
    exact Nat.div_add_mod (unit.length - 40) 256
  exact ⟨unit1,
    { rejoin_ok := hrej
      length := hlen1
      wire_eq := hfull_eq
      source := hsrc_eq
      destination := hdst_eq
      payload_length := hpl1 }⟩

#print axioms ipv6_rejoin_eq_rebuildEcn6_static

/-! ## `V6HeldData` and `v6_reassembled_spec` -/

/-- All invariants and RFC proof data carried when `v6.reassembled` returns
`Arrival.Held` — lets `IpLayerTop` discharge `HeldThen` in a few lines. -/
structure V6HeldStoredData
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (protocol : FictionetSpec.Ip.Ipv6Config := protocolConfig6 (hostOf c e4 e6 g4 g6)) where
  idx : Usize
  k : FictionetSpec.Ip.Host.Key
  r : FictionetSpec.Ip.Host.Reassembly
  n : Nat
  z : FictionetSpec.Ip.Host.Zero
  body : Bytes
  code : Nat
  cast : fictionet_interface_packets.LinkCast
  unit : Slice U8
  u : fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))
  heldInv : ReasmHeldInv mem (hostOf c e4 e6 g4 g6) s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV6 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V6 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit mem s.reasm idx = ok unit
  heldOk : v6.held cast unit = ok (some u)
  memQ : (k, r) ∈ q.reasm
  heldEq : q.held = some k
  kV6 : ∃ sv dv i, k = .v6 sv dv i
  notAbandoned : r.abandoned = false
  notTooLong : ¬ r.TooLong
  finished : Finished r n z
  reasmBody : Reassembles r.fragments n body
  reasmEcn : ReassemblyEcn r.fragments code
  fullEq : wire unit.val = rebuildEcn6 z body code
  linkEq : (cast != .Unicast) = z.linkGroup
  outcome :
    (∃ pr rec6,
      Recv6 (hostOf c e4 e6 g4 g6) (wire unit.val) (cast != .Unicast) (.transport pr rec6) ∧
      (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos) ∧
      ReadUp6 u (.upward (.transport pr rec6)) ∧
      (∀ pr' dg', u = .Upward (.Transport pr' dg') →
        wire dg'.packet.val = wire unit.val ∧ dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max) ∧
          V6ReleasedKeeps unit) ∨
    (∃ pos out pr x,
      Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
      RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧
      ReadUp6 u (.upward out) ∧
      (∀ (q : Whole.State) now st st' sent6 sent6Frag,
        (match x with
         | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) st now (Whole.key6 q0)
             mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6)) st'
         | _ => st' = st) →
        Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (wire unit.val) pos
          (.toUpperLayer pr x) [] sent6Frag st' true) ∧
      V6Released c e4 e6 g4 g6 unit x ∧ Icmp6Reads (wire unit.val) pos x)
  hostInv : IpInv0 mem c e4 e6 g4 g6 s { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }
  reasm6Stored : ReasmV6Stored protocol (q.reasm.filter (fun e => decide (e.1 ≠ k)))

/-- The existing live-profile result extends the same held data and stored
remainder, adding only its stronger live-admission certificate. -/
structure V6HeldData
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (storedCfg : HostConfig := hostOf c e4 e6 g4 g6)
    extends V6HeldStoredData mem c e4 e6 g4 g6 s q (protocolConfig6 storedCfg) where
  reasm6Inv : ReasmV6Inv storedCfg
    (q.reasm.filter (fun e => decide (e.1 ≠ toV6HeldStoredData.k)))

/-- The actual held datagram carries stored remainder facts unconditionally
and the old live remainder only under its original incoming guard. -/
def V6HeldCarried
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (live : Prop) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) : Prop :=
  ∃ data : V6HeldStoredData mem c e4 e6 g4 g6 s q,
    live → ReasmV6Inv (hostOf c e4 e6 g4 g6) (q.reasm.filter (fun e => decide (e.1 ≠ data.k)))

theorem v6HeldCarried_live
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {live : Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State}
    (input : live) (held : V6HeldCarried mem c e4 e6 g4 g6 live s q) :
    Nonempty (V6HeldData mem c e4 e6 g4 g6 s q) := by
  obtain ⟨data, admitted⟩ := held
  exact ⟨{ toV6HeldStoredData := data, reasm6Inv := admitted input }⟩

/-- The silent step `ev` from `q1` to `q2` that follows an IPv6 fragment or reassembly (a
completion or a drop): nothing in or out, at no time or at `t`, keeping `IpInv` with `s'`, the
table facts `tableOk`, and the records of sent IPv4 datagrams of `q`. -/
structure SilentStep6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop)
    (q1 : Whole.State) (ev : Whole.Ev) (q2 : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 ev q2
  below : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = []
  above : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = []
  up : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = []
  down : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = []
  time : ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t)
  inv : IpInv mem c e4 e6 g4 g6 s' q2
  table : tableOk q2.reasm
  sent4_eq : q2.sent4 = q.sent4

/-- What `v6.reassembled` on a finished IPv6 slot gives: the action `a`, the state
`s'`, and either the datagram held for delivery or the step the completion takes. -/
structure V6ReassembledStaticPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (storedProtocol : FictionetSpec.Ip.Ipv6Config) (now : U64) (atIdx : Usize)
    (k : FictionetSpec.Ip.Host.Key)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  reassembled_ok : v6.reassembled mem s now atIdx = ok (a, s')
  core : HostSameCore s.host { s'.host with pmtu6 := s.host.pmtu6 }
  outcome : ((a = .Held ∧ Nonempty (V6HeldStoredData mem c e4 e6 g4 g6 s' { q with held := some k } storedProtocol)) ∨
       (a = .Done ∧ ∃ ev q', SilentStep6 mem c e4 e6 g4 g6 now.val s' q (ReasmV6Stored storedProtocol)
         { q with held := some k } ev q'))

/-- Current packet admission governs completion; retained entries need
only their stored packet facts and original slot semantics. -/
theorem v6_reassembled_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (storedProtocol : FictionetSpec.Ip.Ipv6Config) (hinv6 : ReasmV6Stored storedProtocol q.reasm)
    (now : U64) (hnow_eq : now.val = s.host.now.val) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (z : FictionetSpec.Ip.Host.Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (current : Bytes) (admitted : Addressed6 (hostOf c e4 e6 g4 g6) current)
    (currentKey : ∀ source destination ident, k = .v6 source destination ident →
      destination6 current = destination) :
    ∃ a s', V6ReassembledStaticPost mem c e4 e6 g4 g6 s q storedProtocol now atIdx k a s' := by
  let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  have hinv6_rest : ReasmV6Stored storedProtocol qrRest := reasmV6Stored_filter hinv6 _
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl; rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, hmut_post⟩ :=
    reasm_unit_mut_spec mem s.reasm atIdx hinv.reasm.wf hat hnf_sl ss bs hss hbs
  have humut := hmut_post.ok_eq
  have hu_val := hmut_post.val_eq
  have hu_len := hmut_post.len_eq
  have hbackU := hmut_post.write_back
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl
  have htot_sl : sl.total ≠ reasm.UNKNOWN := htot_ne
  rw [hsl1] at hu_val hu_len; simp only [htot_sl, ↓reduceIte] at hu_val hu_len
  have hk_v6 : ∃ sv dv i, k = .v6 sv dv i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv6_sl] at hk; exact ⟨_, _, _, hk⟩
  have hr_nab : r.abandoned = false := by
    rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath] at hab; cases hab
  have hG := hmatch.gathering hgath
  have hreach_eq := hG.reach_eq
  have hecn_fold := hG.ecn_eq
  have hecn_nmix := hG.ecn_no_mix
  have hzero_m := hG.zero_kept
  obtain ⟨_, hhd128, hlg_eq, hv6_m⟩ := hzero_m z hfin.2.2
  rw [hv6_sl] at hv6_m
  obtain ⟨_, hnext_eq, hfield_eq, hzh_eq, _, hecn_first, _⟩ := hv6_m
  have hzok : V6ZeroStored storedProtocol z := (hinv6 k r hmem hk_v6).1 z hfin.2.2
  have currentHeader : Addressed6 (hostOf c e4 e6 g4 g6) z.header := by
    obtain ⟨source, destination, ident, keyed⟩ := hk_v6
    have storedKey := (hinv6 k r hmem ⟨source, destination, ident, keyed⟩).2.2 z hfin.2.2
      source destination ident keyed
    exact addressed6_of_source_and_current_destination c e4 e6 g4 g6 hinv.cfgOk z.header current
      hzok.head40 hzok.headerSource admitted (storedKey.trans (currentKey source destination ident keyed).symm)
  have hlg_cast : (sl.cast != .Unicast) = z.linkGroup := by
    rw [hlg_eq]; cases sl.cast <;> simp [linkOf, bne]
  have hwf_s := hinv.reasm.wf
  obtain ⟨ss0, bs0, hsl0⟩ := hwf_s.memSlices
  have hss0 := hsl0.slots_ref
  have hbs0 := hsl0.memory_ref
  have hcnt_le := hsl0.count_le
  have hblen := hsl0.memory_fit
  have hswfs := hsl0.slot_wf
  have hheld_iff := hsl0.held_iff
  have huniq := hsl0.keys_distinct
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh := (hheld_iff atIdx.val hat).mpr heq.symm
    change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.reasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hinv.reasm.pairwise k
  have hnot_in_rest : ∀ q0, (k, q0) ∉ qrRest := by
    intro q0 hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
  have hfree_after : ∀ (u' : Slice U8), u'.length = unit.length →
      ∃ r1, reasm.Reassembly.free mem (backU u') atIdx = ok r1 ∧
        ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest ∧ r1.count = s.reasm.count ∧
          r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding := by
    intro u' hu'l
    obtain ⟨hwf', hslots', hcnt', hdm', hhold', _, _, bs', hbs', hbs'l, _, hother'⟩ := hbackU u' hu'l
    obtain ⟨ss', bs'0, hsl'⟩ := hwf'.memSlices
    have hss' := hsl'.slots_ref
    have hbs'0 := hsl'.memory_ref
    have hcnt'le := hsl'.count_le
    have hblen' := hsl'.memory_fit
    have hswfs' := hsl'.slot_wf
    have hheld' := hsl'.held_iff
    have huniq' := hsl'.keys_distinct
    rw [hslots', hss, Result.ok.injEq] at hss'; subst hss'
    rw [hbs', Result.ok.injEq] at hbs'0; subst hbs'0
    have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backU u').slots = ok ss1 ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backU u').memory = ok bs1 ∧
        ∃ (hcnt1 : (backU u').count.val ≤ ss1.length),
          (backU u').count.val * slotBytesNat (backU u').data_max.val ≤ bs1.length ∧
          (∀ (i : Nat) (hi : i < (backU u').count.val),
            SlotWf (backU u').data_max.val bs1 i (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
          (∀ (i : Nat) (hi : i < (backU u').count.val), i ≠ atIdx.val →
            ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = (backU u').holding.val)) ∧
          (∀ (i j : Nat) (hi : i < (backU u').count.val) (hj : j < (backU u').count.val),
            i ≠ j →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
              (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
          (∀ (i : Nat), i < (backU u').count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches (hostOf c e4 e6 g4 g6) (backU u').data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < (backU u').count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches (hostOf c e4 e6 g4 g6) (backU u').data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
      refine ⟨ss, bs', by rw [hslots']; exact hss, hbs', hcnt'le, hblen', hswfs', fun i hi _ => hheld' i hi, huniq', ?_, ?_⟩
      · intro i hi hilen hne hact; rw [hcnt'] at hi
        obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
        have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
          intro heq
          exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
            (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
        refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
      · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
        obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
        have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
        refine ⟨i, by rw [hcnt']; exact hi, hilen, hne, hact, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
    obtain ⟨r1, hfree_post⟩ :=
      reasm_free_other_spec mem (hostOf c e4 e6 g4 g6) (backU u') qrRest atIdx hwf'.laws
        hwf'.dataMaxBound hwf'.dataMaxAligned hwf'.holdingBound (by rw [hcnt']; exact hat)
        (by rw [hhold']; exact hhold_ne) hpw_rest hslices
    have hfree := hfree_post.ok_eq
    have hrinv1 := hfree_post.inv
    have hc1 := hfree_post.count_eq
    have hd1 := hfree_post.data_max_eq
    have hh1 := hfree_post.holding_eq
    exact ⟨r1, hfree, hrinv1, hc1.trans hcnt', hd1.trans hdm', hh1.trans hhold'⟩
  have hinv_drop0 : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest → r1.count = s.reasm.count →
      r1.data_max = s.reasm.data_max →
      IpInv0 mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } := fun r1 hr1 hc1 hd1 =>
    { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk, pmax := hinv.pmax.frame rfl rfl rfl,
      addr4 := hinv.addr4, addr6 := hinv.addr6, groups4 := hinv.groups4, groups6 := hinv.groups6,
      last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
      reasm := hr1, reasmV4Ok := fun k0 r0 hm0 hv40 => hinv.reasmV4Ok k0 r0 (List.mem_filter.mp hm0).1 hv40,
      owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
      owedOk := hinv.owedOk, limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow,
      paths := hinv.paths, sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, defaults := hinv.defaults,
      frozen := hinv.frozen_of rfl rfl hc1 rfl hd1,
      sound := fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1,
      v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1,
      pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
  have hinv_drop : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest ∧ r1.count = s.reasm.count ∧
        r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding →
      IpInv mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } := fun r1 hr1 =>
    { hinv_drop0 r1 hr1.1 hr1.2.1 hr1.2.2.1 with
      holdNone := by show r1.holding = r1.count; rw [hr1.2.2.2, hr1.2.1]; exact hinv.holdNone }
  let hdrRaw := wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val)
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = hdrRaw ++ body := by
    have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
      have htot_le : sl.total.val ≤ s.reasm.data_max.val := by
        rcases (hswfs atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu | ⟨_, hle⟩
        · exact absurd hu htot_ne
        · exact hle
      have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
      have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simpa [Slice.length] using (show _ ≤ bs.length by omega)
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs, wire_append]
  have hhdr_len : hdrRaw.length = z.header.length := by
    have := congrArg List.length hzh_eq; rw [List.length_set] at this; exact this
  have hzh_len : z.header.length = sl.head.val := by
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    have hhl_r : hdrRaw.length = sl.head.val := by
      have h128 : sl.head.val ≤ 128 := hhd128
      unfold hdrRaw slotHeadBytes; rw [wire_length, List.slice_length]
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simp only [Slice.length] at hsb; omega
    omega
  have h40_u : 40 ≤ unit.length := by have := hzok.head40; omega
  obtain ⟨ecn0, hecn0_ok, hecn0_v, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read unit (by omega))
  have hecn0_eq : ecn0.val = byteAt z.header 1 / 16 % 4 := by
    rw [hecn0_v]; unfold ecnField
    have hb1 : byteAt (wire unit.val) 1 = byteAt z.header 1 := by
      rw [hunit_app, ← hzh_eq]; unfold byteAt
      rw [List.getElem?_append_left (by have := hzok.head40; omega),
        List.getElem?_set_ne (by rw [hfield_eq]; rcases hzok.fieldPos with h6 | ⟨h40f, _⟩ <;> omega)]
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl, hb1]; rfl
  have hecn0_in : ecn0.val % 4 ∈ r.fragments.map Fragment.ecn := by
    rw [hecn0_eq, Nat.mod_mod]; exact hecn_first
  have hnomix_in : ¬ (0 ∈ r.fragments.map Fragment.ecn ∧ 3 ∈ r.fragments.map Fragment.ecn) := by
    intro ⟨h0, h3⟩
    have hbit0 : (sl.ecn.val).testBit 0 = true := by rw [hecn_fold, testBit_fold]; simp [h0]
    have hbit3 : (sl.ecn.val).testBit 3 = true := by rw [hecn_fold, testBit_fold]; simp [h3]
    have h9 : sl.ecn.val &&& 9 = 9 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      match j with
      | 0 => simp [hbit0]
      | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
      | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
      | 3 => simp [hbit3]
      | j + 4 =>
        have hlt : 9 < 2 ^ (j + 4) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ j + 4 by omega); omega
        have h9j : (9 : Nat).testBit (j + 4) = false := by rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
        simp [h9j]
    exact hecn_nmix h9
  obtain ⟨code, hcode_ok, hcode_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn ecn0 hecn_fold hecn0_in hnomix_in
  by_cases hfit65 : unit.length - 40 ≤ 65535
  · obtain ⟨unit1, hrej⟩ :=
      ipv6_rejoin_eq_rebuildEcn6_static unit sl.field sl.next code hdrRaw body z hunit_app hzh_eq hfield_eq
        hzok.head40 hzok.fieldPos hcode_rfc.1 hfit65
    have hrej_ok := hrej.rejoin_ok
    have hlen1 := hrej.length
    have hfull_eq := hrej.wire_eq
    have sourceEq := hrej.source
    have destinationEq := hrej.destination
    have hpl1 := hrej.payload_length
    have haddr1 : Addressed6 (hostOf c e4 e6 g4 g6) (wire unit1.val) := by
      unfold Addressed6 at currentHeader ⊢
      rw [sourceEq, destinationEq]
      exact currentHeader
    have hnot_tl : ¬ r.TooLong := by
      rintro ⟨z', hz', hgt⟩
      rw [hfin.2.2, Option.some.injEq] at hz'; subst hz'
      have hreach_le : sl.reach.val ≤ sl.total.val := by
        rcases (hswfs atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu | ⟨hge, _⟩
        · exact absurd hu htot_ne
        · exact hge
      have hreach_eq' : sl.reach.val = r.reach := hreach_eq
      have : unit.length = sl.head.val + sl.total.val := hu_len
      have := hzok.head40
      omega
    let r_mut := backU unit1
    obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ := hbackU unit1 hlen1
    obtain ⟨ou, hheld_op, hheld_post⟩ := v6_held_spec c e4 e6 g4 g6 hinv.cfgOk sl.cast unit1 haddr1
    have hprefix : v6.reassembled mem s now atIdx =
        (if core.option.Option.is_some ou then do
           let r1 ← reasm.Reassembly.hold mem r_mut atIdx
           ok (fictionet_core.layer.Arrival.Held, { s with reasm := r1 })
         else do
           let r1 ← fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes unit1
           let h ← match r1 with
             | .Ok h1 =>
               match h1.tail with
               | .Upper i1 icmp_at =>
                 match i1 with
                 | UScalar.mk (58#8) => v6.echo_whole mem s.host now h1 icmp_at unit1
                 | _ => ok s.host
               | .Ipsec _ _ => ok s.host
               | .NoNext _ => ok s.host
               | .Fragment _ => ok s.host
             | .Err refusal => do
               let o1 ← v6.problem_of refusal
               match o1 with
               | none => ok s.host
               | some problem => v6.parameter mem s.host now sl.cast unit1 problem
           let r2 ← reasm.Reassembly.free mem r_mut atIdx
           ok (fictionet_core.layer.Arrival.Done, { host := h, reasm := r2 })) := by
      unfold v6.reassembled
      refine v6_step_bind hslot (v6_step_bind humut (v6_step_bind hecn0_ok (v6_step_bind hcode_ok (v6_step_bind hrej_ok ?_))))
      change (if true = true then _ else _) = _; simp only [↓reduceIte]
      exact v6_step_bind hunit_m (v6_step_bind hheld_op rfl)
    cases ou with
    | some u =>
      have hother_hold : ∀ ss1 bs1,
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_mut.slots = ok ss1 →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_mut.memory = ok bs1 →
          (∀ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).phase ≠ .Free ∧ keyOf (ss1.val[atIdx.val]'h).key = k) ∧
          (∀ (i : Nat), i < r_mut.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches (hostOf c e4 e6 g4 g6) r_mut.data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < r_mut.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches (hostOf c e4 e6 g4 g6) r_mut.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
        intro ss1 bs1 hss1 hbs1
        rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
        rw [hbs_m, Result.ok.injEq] at hbs1; subst hbs1
        refine ⟨fun h => ⟨(by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc), hmatch.keyEq.symm⟩, ?_, ?_⟩
        · intro i hi hilen hne hact; rw [hcnt_m] at hi
          obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
          have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
            intro heq
            exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
              (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
          refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
        · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
          obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
          have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
          refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
      obtain ⟨r1, hhold_post⟩ :=
        reasm_hold_other_spec mem (hostOf c e4 e6 g4 g6) r_mut qrRest atIdx k hwf_m
          (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hnot_in_rest hpw_rest hother_hold
      have hhold_op := hhold_post.ok_eq
      have hheldInv1 := hhold_post.held_inv
      have hcnt1 := hhold_post.count_eq
      have hdm1 := hhold_post.data_max_eq
      have hheld_eq := hhold_post.held_eq
      have hkc1 := hhold_post.slot_kept
      have hrun : v6.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
        rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hhold_op, bind_ok]
      have hunit1_r1 : reasm.Reassembly.unit mem r1 atIdx = ok unit1 := by
        have := hheld_eq.trans hunit_m
        have hhi_eq : r1.holding = atIdx := hheldInv1.holdingEq
        have hge1 : ¬ (atIdx ≥ r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
        unfold reasm.Reassembly.held at this; simp only [hhi_eq, hge1, ↓reduceIte] at this; exact this
      have hslot_v6 : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
          ∃ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).key.version = .V6 ∧
            (ss1.val[atIdx.val]'h).cast = sl.cast := by
        intro ss1 hss1
        obtain ⟨ss1', _, hsl1'⟩ := hheldInv1.wf.memSlices
        have hss1' := hsl1'.slots_ref
        have hcnt1_le := hsl1'.count_le
        rw [hss1, Result.ok.injEq] at hss1'; subst hss1'
        have hvl_r1 : atIdx.val < ss1.val.length := by simp only [Slice.length] at hcnt1_le; rw [hcnt1, hcnt_m] at hcnt1_le; omega
        obtain ⟨hk_eq, hc_eq⟩ := hkc1 ss ss1 (by rw [hslots_m]; exact hss) hss1 hvl hvl_r1
        exact ⟨hvl_r1, by rw [hk_eq]; exact hv6_sl, hc_eq⟩
      have hheld_post' :
          (∃ pr rec6,
            Recv6 (hostOf c e4 e6 g4 g6) (wire unit1.val) (sl.cast != .Unicast) (.transport pr rec6) ∧
            (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 pos) ∧
            ReadUp6 u (.upward (.transport pr rec6)) ∧
            (∀ pr' dg', u = .Upward (.Transport pr' dg') →
              wire dg'.packet.val = wire unit1.val ∧ dg'.link = sl.cast ∧ limit6 (wire unit1.val) ≤ U32.max) ∧
          V6ReleasedKeeps unit1) ∨
          (∃ pos out pr x,
            Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 pos ∧
            RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit1.val) out true ∧
            ReadUp6 u (.upward out) ∧
            (∀ (q : Whole.State) now st st' sent6 sent6Frag,
              (match x with
               | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) st now (Whole.key6 q0)
                   mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6)) st'
               | _ => st' = st) →
              Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (wire unit1.val) pos
                (.toUpperLayer pr x) [] sent6Frag st' true) ∧
            V6Released c e4 e6 g4 g6 unit1 x ∧ Icmp6Reads (wire unit1.val) pos x) := by
        rcases hheld_post with ⟨pr, rec6, hrv, hn58, hru, htr_u, hkeep_r⟩ | hright
        · refine Or.inl ⟨pr, rec6, hrv, hn58, hru, fun pr' dg' heq => ?_, hkeep_r⟩
          obtain ⟨hpw, hlk, hlim32⟩ := htr_u pr' dg' heq
          have hlim_eq_len : limit6 (wire unit1.val) = (wire unit1.val).length := by
            have h40_u : 40 ≤ (wire unit1.val).length := by
              rw [wire_length]; show 40 ≤ unit1.length; rw [hlen1]
              have := congrArg List.length hunit_app
              rw [wire_length, List.length_append] at this
              have hzh_l : hdrRaw.length = z.header.length := by
                have := congrArg List.length hzh_eq; rw [List.length_set] at this; exact this
              have := hzok.head40; show 40 ≤ unit.val.length; omega
            have hpl_u : v6PayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by
              rw [hpl1, wire_length]
            have hpl_pos_or_0 : v6PacketPayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by
              unfold v6PacketPayloadLength
              by_cases h0 : v6PayloadLength (wire unit1.val) = 0
              · rw [v6_if_t h0]
                have hlen40 : (wire unit1.val).length = 40 := by omega
                have hj_none : v6ValidJumboField (wire unit1.val) = none := by
                  unfold v6ValidJumboField v6JumboField
                  rw [v6_if_f (fun h => by have := h.2; omega)]; rfl
                rw [hj_none]; simp [hlen40]
              · rw [v6_if_f h0, hpl_u]
            unfold limit6 payloadLength6; rw [hpl_pos_or_0]; omega
          exact ⟨by rw [hpw, hlim_eq_len, List.take_length], hlk, hlim32⟩
        · exact Or.inr hright
      refine ⟨.Held, { s with reasm := r1 },
        { reassembled_ok := hrun
          core := hostSameCore_refl s.host
          outcome := Or.inl ⟨rfl, ⟨?_⟩⟩ }⟩
      exact
        { idx := atIdx, k := k, r := r, n := sl.total.val, z := z, body := body, code := code.val,
          cast := sl.cast, unit := unit1, u := u,
          heldInv := hheldInv1, idxLt := by rw [hcnt1, hcnt_m]; exact hat,
          holdingEq := hheldInv1.holdingEq, slotV6 := hslot_v6, unitOk := hunit1_r1, heldOk := hheld_op,
          memQ := hmem, heldEq := rfl, kV6 := hk_v6, notAbandoned := hr_nab, notTooLong := hnot_tl,
          finished := hfin, reasmBody := hreasm, reasmEcn := hcode_rfc, fullEq := hfull_eq,
          linkEq := hlg_cast, outcome := hheld_post',
          hostInv := by
            have hq0 : ({ q with reasm := qrRest, held := none } : Whole.State) = { q with reasm := qrRest } := by
              have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]
            rw [hq0]; exact hinv_drop0 r1 hheldInv1.toReasmInv (hcnt1.trans hcnt_m) (hdm1.trans hdm_m),
          reasm6Stored := hinv6_rest }
    | none =>
      obtain ⟨r2, hfree, hr2⟩ := hfree_after unit1 hlen1
      have hlim_u1_le32 : limit6 (wire unit1.val) ≤ U32.max := by
        have h40_u1 : 40 ≤ (wire unit1.val).length := by rw [wire_length]; show 40 ≤ unit1.length; omega
        have hpl_u1 : v6PayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by rw [hpl1, wire_length]
        have hpl_pkt : v6PacketPayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by
          unfold v6PacketPayloadLength
          by_cases h0 : v6PayloadLength (wire unit1.val) = 0
          · rw [v6_if_t h0]
            have hlen40 : (wire unit1.val).length = 40 := by omega
            have hj_none : v6ValidJumboField (wire unit1.val) = none := by
              unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => by have := h.2; omega)]; rfl
            rw [hj_none]; simp [hlen40]
          · rw [v6_if_f h0, hpl_u1]
        have hlim_eq : limit6 (wire unit1.val) = unit1.length := by
          have hu1l : unit1.val.length = unit1.length := rfl
          unfold limit6 payloadLength6; rw [hpl_pkt, wire_length, hu1l]; omega
        have h32 : (65575 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
        omega
      obtain ⟨hrecv6_none, hicmp6_none⟩ := hheld_post hlim_u1_le32
      have hcomp6_none :
          (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 pos) →
          v6.reassembled mem s now atIdx = ok (.Done, { host := s.host, reasm := r2 }) →
          ∃ a s', V6ReassembledStaticPost mem c e4 e6 g4 g6 s q storedProtocol now atIdx k a s' := by
        intro hno58 hrun
        have hstep_c6 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.completeReasm6 k (wire unit1.val) (sl.cast != .Unicast) .none) { q with reasm := qrRest } :=
          ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
            hfull_eq, hlg_cast, hrecv6_none, hno58, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
        exact ⟨.Done, { host := s.host, reasm := r2 },
          { reassembled_ok := hrun
            core := hostSameCore_refl s.host
            outcome := Or.inr ⟨rfl, _, { q with reasm := qrRest },
                { step := IpLayerRuns.step_completeReasm6_held hinv.heldNone hstep_c6, below := rfl,
                  above := rfl, up := rfl, down := rfl, time := Or.inl rfl, inv := hinv_drop r2 hr2,
                  table := hinv6_rest, sent4_eq := rfl }⟩ }⟩
      obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode unit1)
      cases dec with
      | Ok h1 =>
        obtain ⟨m1, hmean1, hmtail1, hend1_eq, hsrc1_eq, hdst1_eq⟩ := hdec_spec
        have hcond1 : (wire unit1.val).length ≥ 40 ∧ (wire unit1.val).length ≥ 40 + v6PacketPayloadLength (wire unit1.val) ∧
            v6Version (wire unit1.val) = 6 := by
          unfold ipv6Meaning at hmean1
          by_contra hc
          have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6) := hc
          rw [v6_if_f hneg] at hmean1; cases hmean1
        have hno_mj1 : ¬ (v6PayloadLength (wire unit1.val) = 0 ∧ v6NextHeader (wire unit1.val) = nhHopByHop ∧
            v6ValidJumboField (wire unit1.val) = none) := by
          intro hmj
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6 := hcond1
          have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 0 ∧
              v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = nhHopByHop ∧
              v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = none := hmj
          unfold ipv6Meaning ipv6Walk at hmean1; rw [v6_if_t hcond', v6_if_t hmj'] at hmean1
          by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
              48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 41
          · rw [v6_if_t h48] at hmean1; dsimp only at hmean1
            cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
                true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 42
                (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 41))).stop <;>
              (rw [hws] at hmean1; cases hmean1)
          · rw [v6_if_f h48] at hmean1; cases hmean1
        have hcw1_eq : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok m1.tail := by
          unfold ipv6Meaning at hmean1
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6 := hcond1
          rw [v6_if_t hcond'] at hmean1
          cases hw : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with
          | error _ =>
            change (match (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m1 at hmean1
            rw [hw] at hmean1; cases hmean1
          | ok t =>
            change (match (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m1 at hmean1
            rw [hw] at hmean1; simp only [Option.some.injEq] at hmean1; rw [← hmean1]
        have hto_wf1 := walkChain_to_walkFrom c e4 e6 g4 g6 (wire unit1.val) hcond1.1 hcond1.2.1 hno_mj1
        cases htl1 : h1.tail with
        | Ipsec pr_i at_i =>
          have hcw_i : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.ipsec pr_i.val at_i.val) := by
            rw [hcw1_eq, hmtail1, htl1]
          obtain ⟨h5051, hwk⟩ := hto_wf1.ipsec pr_i.val at_i.val hcw_i
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; injection hw with hp _; rcases h5051 with h5051 | h5051 <;> omega) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | NoNext at_n =>
          have hcw_n : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.noNext at_n.val) := by
            rw [hcw1_eq, hmtail1, htl1]
          have hwk := hto_wf1.no_next at_n.val hcw_n
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | Fragment at_f =>
          have hcw_f : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.fragmentData (at_f.val + 8)) := by
            rw [hcw1_eq, hmtail1, htl1]
          obtain ⟨_, _, hwk⟩ := hto_wf1.fragment (at_f.val + 8) hcw_f
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | Upper pr1 at1 =>
          have hcw1 : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.upper pr1.val at1.val) := by
            rw [hcw1_eq, hmtail1, htl1]
          have hwf1 := hto_wf1.upper pr1.val at1.val hcw1
          by_cases h58 : pr1 = 58#u8
          · subst h58
            have hacc1 : Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 at1.val := ⟨⟨hcond1.1, hcond1.2.2, hcond1.2.1⟩, haddr1, hwf1⟩
            have hcu1 := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire unit1.val))
              (v6PayloadLength (wire unit1.val)) (v6Payload (wire unit1.val)) (v6NextHeader (wire unit1.val)) 6 40 true
              58 at1.val (by unfold ipv6Walk at hcw1; rw [v6_if_f hno_mj1] at hcw1; exact hcw1)
            have h40_at1 : 40 ≤ at1.val := (chainUpperAt_bounds _ _ _ _ _ hcu1).1
            have hend1_le : h1.end.val ≤ unit1.length := by rw [hend1_eq]; simpa [wire, wire_length] using hcond1.2.1
            have hle1 : at1.val ≤ h1.end.val := by
              have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu1).2
              have hwl : (wire unit1.val).length = unit1.val.length := wire_length unit1.val
              have hpl_l : (v6Payload (wire unit1.val)).length = v6PacketPayloadLength (wire unit1.val) := by
                unfold v6Payload slice; simp [List.length_take, List.length_drop]; omega
              have hu1l : unit1.val.length = unit1.length := rfl
              rw [hend1_eq]; show at1.val ≤ 40 + v6PacketPayloadLength (wire unit1.val); omega
            have hend1_32 : h1.end.val ≤ U32.max := by
              have : (65575 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
              omega
            obtain ⟨h', paths', hew⟩ :=
              v6_echo_whole_spec mem c e4 e6 g4 g6 { s with reasm := r2 } { q with reasm := qrRest } now (hinv_drop r2 hr2)
                h1 at1 unit1 (by omega) h40_at1 hle1 hend1_le hend1_32 hend1_eq hsrc1_eq hdst1_eq haddr1
                (hicmp6_none at1.val hacc1)
            have hew_ok := hew.echo_whole_ok; have hcore' := hew.core; have hres_ew := hew.outcome
            have hrun_ew : v6.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r2 }) := by
              rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                hdec_ok, bind_ok, htl1, hew_ok, r_mut, hfree]
              exact v6_step_bind (by rfl) rfl
            rcases hres_ew with ⟨act, owe, hanswered⟩ | ⟨hfull, _, hinv'⟩
            · have hans := hanswered.answer; have hrec_match := hanswered.upward
              have hinv' := hanswered.inv
              have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                  (.completeReasmIcmp6 now.val k (wire unit1.val) (sl.cast != .Unicast) .none act owe)
                  { q with owed := q.owed ++ owe, reasm := qrRest, paths := paths' } :=
                ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
                  hfull_eq, hlg_cast, by cases act with | toUpperLayer _ _ => exact hrec_match | _ => rfl,
                  at1.val, paths', q.sent6Frag, hacc1, hans, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
              exact ⟨.Done, { host := h', reasm := r2 },
                { reassembled_ok := hrun_ew
                  core := hcore'
                  outcome := Or.inr ⟨rfl, _, _,
                      { step := IpLayerRuns.step_completeReasmIcmp6_held hinv.heldNone hstep_ic, below := rfl,
                        above := rfl, up := rfl, down := rfl, time := Or.inr rfl, inv := hinv', table := hinv6_rest,
                        sent4_eq := rfl }⟩ }⟩
            · have hq_ne : q.ring ≤ q.owed.length := by
                have h1 := hinv.frozen.2.1; have h2 := hinv.owed.frames_len
                have h3 := hfull; dsimp only at h1 h2 h3 ⊢; omega
              have hstep_full : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm6 k) { q with reasm := qrRest } :=
                ⟨r, hmem, hk_v6, Or.inl ⟨sl.total.val, z, hfin,
                  Or.inr ⟨hq_ne, body, code.val, hreasm, hcode_rfc, Or.inl ⟨at1.val, by rw [← hfull_eq]; exact hacc1⟩⟩⟩,
                  by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
              exact ⟨.Done, { host := h', reasm := r2 },
                { reassembled_ok := hrun_ew
                  core := hcore'
                  outcome := Or.inr ⟨rfl, .dropReasm6 k, { q with reasm := qrRest },
                      { step := IpLayerRuns.step_dropReasm6_held hinv.heldNone hstep_full, below := rfl,
                        above := rfl, up := rfl, down := rfl, time := Or.inl rfl, inv := hinv', table := hinv6_rest,
                        sent4_eq := rfl }⟩ }⟩
          · have hrun_oth : v6.reassembled mem s now atIdx = ok (.Done, { host := s.host, reasm := r2 }) := by
              rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                hdec_ok, bind_ok, htl1, r_mut]
              have hm_ne : ∀ (x : U8), x ≠ 58#u8 →
                  (match x with
                   | UScalar.mk (58#8) => v6.echo_whole mem s.host now h1 at1 unit1
                   | _ => ok s.host) = ok s.host := by
                rintro ⟨bv⟩ hne
                by_cases hbv : bv = 58#8
                · subst hbv; exact absurd rfl hne
                · simp [hbv]
              rw [hm_ne pr1 h58, bind_ok, hfree, bind_ok]
            exact hcomp6_none (by
              rintro ⟨pos', ha'⟩; have hw := ha'.2.2; rw [hwf1] at hw; injection hw with hp _
              exact h58 (UScalar.eq_of_val_eq (by change pr1.val = 58; exact hp))) hrun_oth
      | Err refusal =>
        have herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire unit1.val) (Ipv6Walk.spec6 refusal) :=
          (ipv6HasError_hostOf c e4 e6 g4 g6 (wire unit1.val) (Ipv6Walk.spec6 refusal)).mpr (by cases refusal <;> exact hdec_spec)
        have hpo_spec : ∃ op, v6.problem_of refusal = ok op ∧
            match op with
            | none => True
            | some prob =>
              prob.code.val ≤ 3 ∧
              (Ipv6Walk.spec6 refusal).report = .parameterProblem prob.code.val prob.pointer.val ∧
              (prob.group = true ↔ ∃ pos, Ipv6Walk.spec6 refusal = .optionUnrecognized pos 2) := by
          have hcast32 : ∀ (u : Usize), ¬ (u > UScalar.cast .Usize core.num.U32.MAX) → (UScalar.cast .U32 u : U32).val = u.val := by
            intro u hle
            have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
              rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
            have hu : u.val ≤ U32.max := by have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < u.val := fun h => hle h; omega
            rw [UScalar.cast_val_eq]
            have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          cases refusal with
          | Truncated | BadVersion | ExtOverrun _ | OptionOverrun _ | IpsecMalformed _ =>
            exact ⟨none, by unfold v6.problem_of; rfl, trivial⟩
          | OptionUnrecognized pos act =>
            by_cases hlt2 : act < 2#u8
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [v6_if_t hlt2], trivial⟩
            · by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [v6_if_f hlt2, show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · have hge2 : 2 ≤ act.val := by scalar_tac
                refine ⟨some { code := 2#u8, pointer := UScalar.cast .U32 pos, group := decide (act = 2#u8) }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hge2, hcast32 pos hgt], ?_⟩
                · unfold v6.problem_of; dsimp only; rw [v6_if_f hlt2, show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
                · simp only [Ipv6Walk.spec6, Ipv6Error.optionUnrecognized.injEq, decide_eq_true_eq]
                  exact ⟨fun h2 => ⟨pos.val, rfl, by rw [h2]; rfl⟩, fun ⟨_, _, h2⟩ => UScalar.eq_of_val_eq h2⟩
          | HopByHopMisplaced pos =>
            by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
            · refine ⟨some { code := 1#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
          | RoutingUnrecognized pos =>
            by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
            · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
          | FragmentMisaligned =>
            have hng : ¬ (4#usize > UScalar.cast .Usize core.num.U32.MAX) := by
              have h1 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
              intro h; have h2 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < (4#usize : Usize).val := h
              have h3 : (4#usize : Usize).val = 4 := rfl
              have h4 : (4 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
              omega
            refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 4#usize, group := false }, ?_, by dsimp only; decide,
              by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 4#usize hng], by simp [Ipv6Walk.spec6]⟩
            unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hng]; simp [lift, bind_ok]
          | FragmentTooLong pos =>
            by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
            · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
          | FirstFragmentIncomplete =>
            have hng : ¬ (0#usize > UScalar.cast .Usize core.num.U32.MAX) := by intro h; have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < 0 := h; omega
            refine ⟨some { code := 3#u8, pointer := UScalar.cast .U32 0#usize, group := false }, ?_, by dsimp only; decide,
              by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 0#usize hng], by simp [Ipv6Walk.spec6]⟩
            unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hng]; simp [lift, bind_ok]
          | JumboMalformed pos =>
            by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
            · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
        obtain ⟨op, hop_ok, hop_spec⟩ := hpo_spec
        cases op with
        | none =>
          have hno58_err : ¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 pos := by
            rintro ⟨pos, ha⟩
            have hnot_acc := reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire unit1.val) refusal (by cases refusal <;> exact hdec_spec)
            rcases hnot_acc 58 pos ha with h | h <;> omega
          exact hcomp6_none hno58_err (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, hop_ok, r_mut, hfree])
        | some prob =>
          obtain ⟨hcle, hrep_eq, hgrp_iff⟩ := hop_spec
          have hv6_u1 : v6Version (wire unit1.val) = 6 := by
            rw [hfull_eq]; unfold rebuildEcn6 rebuild v6Version byteAt
            rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
              List.getElem?_append_left (by have := hzok.head40; omega)]
            exact hzok.headerV6
          obtain ⟨h', hpar_ok, hcore', hpar_res⟩ :=
            v6_parameter_spec mem c e4 e6 g4 g6 { s with reasm := r2 } { q with reasm := qrRest } now sl.cast unit1 prob
              (Ipv6Walk.spec6 refusal) (hinv_drop r2 hr2) hnow_eq (by omega) hv6_u1 haddr1 herr_host hcle hrep_eq hgrp_iff
          have hrun_par : v6.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r2 }) := by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, hop_ok, hpar_ok, r_mut, hfree]
          rcases hpar_res with ⟨owe, q', hstep_p, hinv'⟩ | ⟨rfl, hfull⟩
          · obtain ⟨hrej_or, hq'_eq⟩ := hstep_p
            have hstep_cr : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                (.completeReasmReject6 now.val k (wire unit1.val) (sl.cast != .Unicast) (Ipv6Walk.spec6 refusal) owe) q' := by
              refine ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
                hfull_eq, hlg_cast, hrej_or, ?_⟩
              rw [hq'_eq]; have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, qrRest, hhn]
            exact ⟨.Done, { host := h', reasm := r2 },
              { reassembled_ok := hrun_par
                core := hostSameCore_pmtu hcore'
                outcome := Or.inr ⟨rfl, _, q',
                    { step := IpLayerRuns.step_completeReasmReject6_held hinv.heldNone hstep_cr, below := rfl,
                      above := rfl, up := rfl, down := rfl, time := Or.inr rfl, inv := hinv',
                      table := by rw [hq'_eq]; exact hinv6_rest, sent4_eq := by rw [hq'_eq]; rfl }⟩ }⟩
          · have hq_ne : q.ring ≤ q.owed.length := by
              have h1 := hinv.frozen.2.1; have h2 := hinv.owed.frames_len
              have h3 := hfull; dsimp only at h1 h2 h3 ⊢; omega
            have hstep_full : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm6 k) { q with reasm := qrRest } :=
              ⟨r, hmem, hk_v6, Or.inl ⟨sl.total.val, z, hfin,
                Or.inr ⟨hq_ne, body, code.val, hreasm, hcode_rfc, Or.inr ⟨Ipv6Walk.spec6 refusal, by rw [← hfull_eq]; exact herr_host⟩⟩⟩,
                by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
            exact ⟨.Done, { host := s.host, reasm := r2 },
              { reassembled_ok := hrun_par
                core := hcore'
                outcome := Or.inr ⟨rfl, .dropReasm6 k, { q with reasm := qrRest },
                    { step := IpLayerRuns.step_dropReasm6_held hinv.heldNone hstep_full, below := rfl,
                      above := rfl, up := rfl, down := rfl, time := Or.inl rfl, inv := hinv_drop r2 hr2,
                      table := hinv6_rest, sent4_eq := rfl }⟩ }⟩
  · -- `unit.length - 40 > 65535`: `ipv6.rejoin` returns `(false, unit)` -> `reasm.free` -> `dropReasm6 k`!
    obtain ⟨⟨rb, unit1⟩, hrej_ok, hrb_iff, hrb_f, _⟩ := ok_of_spec (Ipv6Write.ipv6_rejoin unit sl.field sl.next code)
    have hrb_false : rb = false := by
      cases rb with
      | false => rfl
      | true => exfalso; exact hfit65 (hrb_iff.mp rfl).2.1
    subst hrb_false
    have hu1_eq : unit1 = unit := hrb_f rfl
    rw [hu1_eq] at hrej_ok
    obtain ⟨r1, hfree, hr1⟩ := hfree_after unit rfl
    have hrun : v6.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
      unfold v6.reassembled
      refine v6_step_bind hslot (v6_step_bind humut (v6_step_bind hecn0_ok (v6_step_bind hcode_ok (v6_step_bind hrej_ok ?_))))
      change (if false = true then _ else _) = _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact v6_step_bind hfree rfl
    have hgt65 : z.header.length - 40 + sl.total.val > 65535 := by
      have : unit.length = sl.head.val + sl.total.val := hu_len
      have := hzok.head40; omega
    have hstep_ov6 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm6 k) { q with reasm := qrRest } :=
      ⟨r, hmem, hk_v6, Or.inl ⟨sl.total.val, z, hfin, Or.inl ⟨rfl, hgt65⟩⟩,
        by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
    exact ⟨.Done, { s with reasm := r1 },
      { reassembled_ok := hrun
        core := hostSameCore_refl s.host
        outcome := Or.inr ⟨rfl, .dropReasm6 k, { q with reasm := qrRest },
            { step := IpLayerRuns.step_dropReasm6_held hinv.heldNone hstep_ov6, below := rfl, above := rfl,
              up := rfl, down := rfl, time := Or.inl rfl, inv := hinv_drop r1 hr1, table := hinv6_rest,
              sent4_eq := rfl }⟩ }⟩

end IpLayerV6
