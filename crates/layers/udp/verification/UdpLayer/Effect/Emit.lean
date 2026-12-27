import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Effect.QueuePop

/-! # Effect of `emit`

`emit_spec`: on the send `prepare` chose, `emit` writes the UDP datagram of the
front entry, takes the entry off its queue and moves the turn on. The only
proof that unfolds `emit`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The socket's resolution marker after a send from `source` to `remote`: an
IPv6 send clears it. -/
def waitAfter : fictionet_core.addresses.Address → fictionet_core.addresses.Address → WaitV6 → WaitV6
  | .V6 _, .V6 _, _ => .None
  | _, _, old => old

/-- The send `emit` finds in `s`: row `row`'s socket `sock` and its write-back
`back`, the front entry `m` with Source Port `port`, the addresses `source` and
`A`, the octets `data`, the queue without the entry `rest`, the turn after and
the datagram's `length`. -/
structure EmitReads (s : Udp X M P R AD) (row : Usize) (sock : Socket M P)
    (back : Option (Socket M P) → R) (m : Meta) (port : U16)
    (source : fictionet_core.addresses.Address) (A : Udp.IpAddrs) (data : Slice U8)
    (rest : Queue M P) (turn length : Usize) : Prop where
  /-- `prepare` chose the row. -/
  chosen : s.chosen = row
  /-- The row's socket and its write-back. -/
  slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows row = ok (some sock, back)
  /-- The send queue holds an entry. -/
  nonempty : sock.tx.len ≠ 0#usize
  /-- The front entry. -/
  front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m)
  /-- It is a send. -/
  entry : ∃ check tos hop_limit df, m.entry = .Outbound port check tos hop_limit df
  /-- The source: the entry's own for a bootstrap send, else what it resolves to. -/
  sourced : ∃ boots, Udp.first_boots mem { s with chosen := core.num.Usize.MAX } row = ok boots ∧
    (if boots then ok m.local else resolved m.local s.source4 s.source6) = ok source
  /-- The addresses given to IP. -/
  addresses : SameIp source m.remote A
  /-- The entry's octets. -/
  octets : Queue.front_data mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok data
  /-- They are as many as the entry says. -/
  sized : data.length = m.len.val
  /-- Header and octets together. -/
  total : HEADER + m.len = ok length
  /-- The length as a number. -/
  length_eq : length.val = 8 + m.len.val
  /-- It fits the Length field. -/
  fits : length.val ≤ Udp.maxLength
  /-- The queue without the entry. -/
  popped : Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok rest
  /-- The turn after this row. -/
  next : row + 1#usize = ok turn

/-- `emit` writes `rfc/udp`'s layout of the front entry's datagram, checksum
computed, into a buffer of its length. -/
theorem emit_spec {s : Udp X M P R AD} {row : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    {m : Meta} {port : U16} {source : fictionet_core.addresses.Address} {A : Udp.IpAddrs}
    {data : Slice U8} {rest : Queue M P} {turn length : Usize}
    (reads : EmitReads mem s row sock back m port source A data rest turn length)
    (now : U64) {out : Slice U8} (room : out.length = length.val) :
    ∃ out', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out =
        ok ({ s with
          rows := back (some { sock with tx := rest, wait_v6 := waitAfter source m.remote sock.wait_v6 })
          turn := turn, chosen := core.num.Usize.MAX }, out') ∧
      octs out'.val = Udp.layout ⟨port.val, m.port.val, octs data.val⟩
        (Udp.transmittedChecksum (Udp.computedChecksum A
          (Udp.layout ⟨port.val, m.port.val, octs data.val⟩ 0))) ∧
      Udp.Encodes { addrs := A } ⟨port.val, m.port.val, octs data.val⟩ (octs out'.val) := by
  obtain ⟨check, tos, hop_limit, df, entry⟩ := reads.entry
  obtain ⟨boots, firstBoots, sourceRead⟩ := reads.sourced
  obtain ⟨x, named, same_⟩ := udp_addresses_spec source m.remote A reads.addresses
  have fits := reads.fits
  simp only [Udp.maxLength] at fits
  obtain ⟨o, wrote⟩ := begin_copy_seal_rfc x A same_ port m.port length data out
    (by rw [reads.length_eq, reads.sized]) room fits
  have begins := wrote.begin_ok
  have tail := wrote.tail_ok
  have copies := wrote.copy_ok
  have seals := wrote.seal_ok
  have pops := (UdpQueue.pop_front_eq_pop _ _ _ _ _ reads.nonempty).trans reads.popped
  have sized : Slice.len out = length := UScalar.eq_of_val_eq (by rw [slice_len_val, room])
  refine ⟨o.out2, ?_, wrote.octets, wrote.encodes⟩
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
  rw [reads.chosen]
  cases remote : m.remote <;> cases localAddr : source <;>
    simp only [remote, localAddr, UdpEffect.udp_addresses_v4, UdpEffect.udp_addresses_v6,
      UdpEffect.udp_addresses_v4_v6, UdpEffect.udp_addresses_v6_v4, Result.ok.injEq, Option.some.injEq]
      at named <;> try contradiction
  all_goals simp [lift, firstBoots, sourceRead, reads.slot, reads.front, reads.total, sized, entry, named,
    begins, reads.octets, tail, copies, seals, pops, reads.next, remote, localAddr, waitAfter]

/-- Every run of `emit` writes the chosen row alone, and leaves a socket there put off or not as it was. -/
theorem emit_run {s s' : Udp X M P R AD} {now : U64} {out out' : Slice U8}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out = ok (s', out')) :
    s'.deferred_at = s.deferred_at ∧ ∃ slot back new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (slot, back) ∧
      s'.rows = back new ∧ new.map (·.deferred) = slot.map (·.deferred) := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none => cases (Library.ok_pair_inj run).1; exact ⟨rfl, _, _, _, row, rfl, rfl⟩
  | some _ =>
    obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
    cases head with
    | none => cases (Library.ok_pair_inj run).1; exact ⟨rfl, _, _, _, row, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases (Library.ok_pair_inj run).1; exact ⟨rfl, _, _, _, row, rfl, rfl⟩
      · iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).1
        exact ⟨rfl, _, _, _, row, rfl, rfl⟩

end UdpLayerSim
