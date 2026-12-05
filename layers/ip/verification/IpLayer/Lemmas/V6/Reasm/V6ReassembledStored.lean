import IpLayer.Lemmas.V6.Reasm.V6ReassembledStatic

/-! # IPv6 reassembly (`v6.held`, `v6.timed_out`, `v6.reassembled`)

This file: `v6_reassembled_stored_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- What `v6.reassembled` on a finished IPv6 slot gives when the retained
reassemblies keep the live invariant of `storedCfg`. -/
structure V6ReassembledStoredPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (storedCfg : HostConfig) (now : U64) (atIdx : Usize)
    (k : FictionetSpec.Ip.Host.Key)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  reassembled_ok : v6.reassembled mem s now atIdx = ok (a, s')
  core : HostSameCore s.host { s'.host with pmtu6 := s.host.pmtu6 }
  outcome : ((a = .Held ∧ Nonempty (V6HeldData mem c e4 e6 g4 g6 s' { q with held := some k } storedCfg)) ∨
       (a = .Done ∧ ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
         ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some now.val) ∧
         IpInv mem c e4 e6 g4 g6 s' q' ∧ ReasmV6Inv storedCfg q'.reasm ∧ q'.sent4 = q.sent4))

theorem v6_reassembled_stored_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (storedCfg : HostConfig) (hinv6 : ReasmV6Inv storedCfg q.reasm)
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
    ∃ a s', V6ReassembledStoredPost mem c e4 e6 g4 g6 s q storedCfg now atIdx k a s' := by
  obtain ⟨a, s', hre⟩ := v6_reassembled_static_spec mem c e4 e6 g4 g6 s q hinv
    (protocolConfig6 storedCfg) (reasmV6Inv_stored hinv6) now hnow_eq atIdx hat ss bs hss hbs hvl
    hgath hv6_sl k r z hmem hmatch htot_ne hfin hreasm current admitted currentKey
  refine ⟨a, s',
    { reassembled_ok := hre.reassembled_ok
      core := hre.core
      outcome := ?_ }⟩
  rcases hre.outcome with ⟨held, ⟨data⟩⟩ | ⟨done, ev, q', step, below, above, up, down, time, inv', _, sent4⟩
  · exact Or.inl ⟨held, ⟨{ toV6HeldStoredData := data, reasm6Inv := reasmV6Inv_filter hinv6 _ }⟩⟩
  · have noFragment : ∀ t p group position field, ev ≠ .frag6 t p group position field := by
      intro t p group position field equal
      rw [equal] at below
      change [Whole.Below.input (.ipv6 p group)] = [] at below
      contradiction
    have liveAfter : ReasmV6Inv storedCfg q'.reasm :=
      reasmV6Entries_of_step step noFragment hinv6
    exact Or.inr ⟨done, ev, q', step, below, above, up, down, time, inv', liveAfter, sent4⟩

#print axioms v6_reassembled_stored_spec

end IpLayerV6
