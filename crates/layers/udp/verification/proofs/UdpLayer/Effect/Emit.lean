import CoreProofs.Lemmas.CountedLength
import UdpLayer.Effect.MetaOptions
import UdpLayer.Effect.WriteBehind
import UdpLayer.Lemmas.Rfc.Copy

/-! # Effect of `emit`

`emit_spec`: on the send `prepare` chose, `emit` writes the UDP datagram of the
socket's next entry, takes the entry off its queue and moves the turn on. The only
proof that unfolds `emit`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The send `emit` finds in `s`: row `row`'s socket `sock` and its write-back
`back`, the entry `m` it sends next with Source Port `port`, the addresses `source` and
`A`, its IP options `front`, the octets `data`, the queue without the entry `rest`,
the turn after and the `length` of the options and the datagram. -/
structure EmitReads (s : Udp X M P R AD) (row : Usize) (sock : Socket M P)
    (back : Option (Socket M P) → R) (m : Meta) (port : U16)
    (source : fictionet_core.addresses.Address) (A : Udp.IpAddrs) (front data : Slice U8)
    (rest : Queue M P) (turn length : Usize) : Prop where
  /-- `prepare` chose the row. -/
  chosen : s.chosen = row
  /-- The row's socket and its write-back. -/
  slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows row = ok (some sock, back)
  /-- The entry it sends next. -/
  next : Queue.at mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting = ok (some m)
  /-- It is a send. -/
  entry : ∃ check tos hop_limit df opts, m.entry = .Outbound port check tos hop_limit df opts
  /-- The source: the entry's own for a bootstrap send, else what it resolves to. -/
  sourced : ∃ boots, Udp.first_boots mem { s with chosen := core.num.Usize.MAX } row = ok boots ∧
    (if boots then ok m.local else resolved m.local s.source4 s.source6) = ok source
  /-- The addresses given to IP. -/
  addresses : SameIp source m.remote A
  /-- The entry's IP options. -/
  options : Queue.options mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx m = ok front
  /-- They are as many as the entry says. -/
  counted : front.length = (UdpQueue.optionsOf m).val
  /-- The octets behind them. -/
  octets : Queue.data mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx m = ok data
  /-- The two together are as many as the entry says. -/
  sized : front.length + data.length = m.len.val
  /-- Header and octets together. -/
  total : HEADER + m.len = ok length
  /-- The length as a number. -/
  length_eq : length.val = 8 + m.len.val
  /-- It fits the Length field. -/
  fits : length.val ≤ Udp.maxLength
  /-- The queue without the entry. -/
  dropped : Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting = ok rest
  /-- The turn after this row. -/
  after : row + 1#usize = ok turn

/-- `emit` writes the next entry's IP options and `rfc/udp`'s layout of its datagram, checksum
computed, into a buffer of their length. -/
theorem emit_spec {s : Udp X M P R AD} {row : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    {m : Meta} {port : U16} {source : fictionet_core.addresses.Address} {A : Udp.IpAddrs}
    {front data : Slice U8} {rest : Queue M P} {turn length : Usize}
    (reads : EmitReads mem s row sock back m port source A front data rest turn length)
    (now : U64) {out : Slice U8} (room : out.length = length.val) :
    ∃ out', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out =
        ok ({ s with
          rows := back (some { sock with tx := rest })
          turn := turn, chosen := core.num.Usize.MAX }, out') ∧
      octs out'.val = octs front.val ++ Udp.layout ⟨port.val, m.port.val, octs data.val⟩
        (Udp.transmittedChecksum (Udp.computedChecksum (Udp.sourceRouted A (octs front.val))
          (Udp.layout ⟨port.val, m.port.val, octs data.val⟩ 0))) := by
  obtain ⟨check, tos, hop_limit, df, opts, entry⟩ := reads.entry
  obtain ⟨boots, firstBoots, sourceRead⟩ := reads.sourced
  have kept (x : Meta) (is : x = m) : ({ x with entry := .Outbound port check tos hop_limit df opts } : Meta) = m := by
    rw [is, ← entry]
  have fits := reads.fits
  have long := reads.length_eq
  have whole := reads.sized
  simp only [Udp.maxLength] at fits
  have sized : Slice.len out = length := UScalar.eq_of_val_eq (by rw [slice_len_val, room])
  by_cases none_ : UdpQueue.optionsOf m = 0#usize
  · obtain ⟨x, named, same_⟩ := udp_addresses_spec source m.remote A reads.addresses
    have empty : front.length = 0 := by rw [reads.counted, none_]; rfl
    obtain ⟨o, wrote⟩ := begin_copy_seal_rfc x A same_ port m.port length data out (by omega) room fits
    have begins := wrote.begin_ok
    have tail := wrote.tail_ok
    have copies := wrote.copy_ok
    have seals := wrote.seal_ok
    refine ⟨o.out2, ?_, by simp [List.length_eq_zero_iff.1 empty, wrote.octets]⟩
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
    rw [reads.chosen]
    simp only [firstBoots, reads.slot, reads.next, reads.total, sized, entry, sourceRead, bind_ok, uncurry_apply_pair,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, kept m rfl, reads.octets, UdpQueue.options_eq, none_]
    cases remote : m.remote <;> cases localAddr : source <;>
      simp only [remote, localAddr, UdpEffect.udp_addresses_v4, UdpEffect.udp_addresses_v6,
        UdpEffect.udp_addresses_v4_v6, UdpEffect.udp_addresses_v6_v4, Result.ok.injEq, Option.some.injEq]
        at named <;> try contradiction
    all_goals simp [lift, named, begins, tail, copies, seals, reads.dropped, reads.after]
  · obtain ⟨out', wrote, octets⟩ := UdpEffect.write_behind_spec reads.addresses port (options := front) (data := data)
      (out := out) (by omega) (by omega)
    refine ⟨out', ?_, octets⟩
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
    rw [reads.chosen]
    simp only [firstBoots, reads.slot, reads.next, reads.total, sized, entry, sourceRead, bind_ok, uncurry_apply_pair,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, kept m rfl, reads.octets, UdpQueue.options_eq, reads.options,
      bne_iff_ne.2 none_, wrote, reads.dropped, reads.after]

/-- The rows `emit` leaves of `s`, asked to fill `size` octets. -/
inductive EmitRows (s : Udp X M P R AD) (size : Usize) : R → Prop
  /-- There is no datagram of that size to send: the chosen row is put back as it was. -/
  | kept {slot : Option (Socket M P)} {back : Option (Socket M P) → R}
      (chosen : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (slot, back))
      (misfit : ∀ sock m, slot = some sock → Queue.at mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting = ok (some m) → HEADER + m.len ≠ ok size) :
      EmitRows s size (back slot)
  /-- The datagram is sent, and leaves its queue. -/
  | sent {sock : Socket M P} {back : Option (Socket M P) → R} {tx : Queue M P}
      (chosen : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (some sock, back))
      (taken : Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting = ok tx) :
      EmitRows s size (back (some { sock with tx }))

/-- Every run of `emit` writes the chosen row and the turn alone, and fills the buffer it was given. -/
theorem emit_run {s s' : Udp X M P R AD} {now : U64} {out out' : Slice U8}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out = ok (s', out')) :
    ∃ rows turn, s' = { s with rows, turn, chosen := core.num.Usize.MAX } ∧
      EmitRows mem s (Slice.len out) rows ∧ out'.length = out.length := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    exact ⟨_, _, (Library.ok_pair_inj run).1.symm, .kept row fun _ _ none_ => (nomatch none_),
      congrArg Slice.length (Library.ok_pair_inj run).2.symm⟩
  | some sock =>
    obtain ⟨next, read, run⟩ := Library.bind_ok_inv run
    cases next with
    | none =>
      refine ⟨_, _, (Library.ok_pair_inj run).1.symm, .kept row fun _ _ is other => ?_,
        congrArg Slice.length (Library.ok_pair_inj run).2.symm⟩
      obtain rfl := Option.some.inj is
      cases Library.ok_inj (read.symm.trans other)
    | some m =>
      obtain ⟨length, total, run⟩ := Library.bind_ok_inv run
      split at run
      · next misfit =>
        refine ⟨_, _, (Library.ok_pair_inj run).1.symm, .kept row fun _ _ is other fits => ?_,
          congrArg Slice.length (Library.ok_pair_inj run).2.symm⟩
        obtain rfl := Option.some.inj is
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans other))
        obtain rfl := Library.ok_inj (total.symm.trans fits)
        exact bne_iff_ne.1 misfit rfl
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, wrote, run⟩ := Library.bind_ok_inv run
          obtain ⟨tx, taken, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          refine ⟨_, _, (Library.ok_pair_inj run).1.symm, .sent row taken, ?_⟩
          rw [← (Library.ok_pair_inj run).2]
          exact UdpEffect.write_behind_length wrote
        obtain ⟨addrs, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, wrote, run⟩ := Library.bind_ok_inv run
        obtain ⟨tx, taken, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        refine ⟨_, _, (Library.ok_pair_inj run).1.symm, .sent row taken, ?_⟩
        rw [← (Library.ok_pair_inj run).2]
        cases addrs with
        | none =>
          obtain ⟨⟨_, _⟩, h0, wrote⟩ := Library.bind_ok_inv wrote
          obtain ⟨s2, _, wrote⟩ := Library.bind_ok_inv wrote
          cases Library.ok_inj wrote
          exact (Counted.len_index_mut_range_from h0).2 s2
        | some _ =>
          obtain ⟨_, _, wrote⟩ := Library.bind_ok_inv wrote
          obtain ⟨⟨_, _⟩, h0, wrote⟩ := Library.bind_ok_inv wrote
          obtain ⟨⟨_, _, s2⟩, _, wrote⟩ := Library.bind_ok_inv wrote
          obtain ⟨_, _, wrote⟩ := Library.bind_ok_inv wrote
          unfold fictionet_proto_udp.datagram.seal at wrote
          iterate 11 obtain ⟨_, _, wrote⟩ := Library.bind_ok_inv wrote
          obtain ⟨⟨_, _⟩, h1, wrote⟩ := Library.bind_ok_inv wrote
          iterate 2 obtain ⟨_, _, wrote⟩ := Library.bind_ok_inv wrote
          obtain ⟨s5, _, wrote⟩ := Library.bind_ok_inv wrote
          cases Library.ok_inj wrote
          exact ((Counted.len_index_mut_range_to h1).2.2 s5).trans
            ((Counted.len_index_mut_range_from h0).2 s2)

end UdpLayerSim
