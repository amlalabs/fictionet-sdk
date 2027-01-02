import FictionetLayerIp
import CodecMeaning

/-! # `memory::Arenas::fit`, the one place proofs read it

`fit` checks that each arena a layer is given is at least as long as the
layout asks for, and that neither octet count is `usize::MAX`, in order: the IPv4 and IPv6 address arenas, the IPv4 and
IPv6 route arenas, the reassembly slots and octets, and the ICMP messages and
their octets, of which a memory that grows needs only the first. It answers `false` at the first arena that is too short and
`true` when every arena is long enough.

`arenas_fit_effect` states a run as `ArenasFitRun`. It is the only proof that
unfolds `memory.Arenas.fit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- Pure branching effect relation of `memory::Arenas::fit`. -/
inductive ArenasFitRun
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (layout : memory.Layout) :
    Bool → Prop
  /-- The IPv4 address arena is too small. -/
  | shortAddresses4 {s4 : Slice Cidr4}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (belowAddresses4 : Slice.len s4 < layout.addresses4) :
      ArenasFitRun mem arenas layout false
  /-- The IPv6 address arena is too small. -/
  | shortAddresses6 {s4 : Slice Cidr4} {s6 : Slice Cidr6}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (belowAddresses6 : Slice.len s6 < layout.addresses6) :
      ArenasFitRun mem arenas layout false
  /-- The IPv4 route arena is too small. -/
  | shortRoutes4 {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (belowRoutes4 : Slice.len r4 < layout.routes4) :
      ArenasFitRun mem arenas layout false
  /-- The IPv6 route arena is too small. -/
  | shortRoutes6 {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4} {r6 : Slice routes.Route6}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (roomRoutes4 : ¬ Slice.len r4 < layout.routes4)
      (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
      (belowRoutes6 : Slice.len r6 < layout.routes6) :
      ArenasFitRun mem arenas layout false
  /-- The reassembly slot arena is too small. -/
  | shortSlots {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4} {r6 : Slice routes.Route6} {sl : Slice reasm.Slot}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (roomRoutes4 : ¬ Slice.len r4 < layout.routes4)
      (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
      (roomRoutes6 : ¬ Slice.len r6 < layout.routes6)
      (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref arenas.slots = ok sl)
      (belowSlots : Slice.len sl < layout.slots) :
      ArenasFitRun mem arenas layout false
  /-- The reassembly octet arena is too small, or its octets do not fit a `usize`. -/
  | shortReassembly {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4} {r6 : Slice routes.Route6} {sl : Slice reasm.Slot} {re : Slice U8}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (roomRoutes4 : ¬ Slice.len r4 < layout.routes4)
      (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
      (roomRoutes6 : ¬ Slice.len r6 < layout.routes6)
      (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref arenas.slots = ok sl)
      (roomSlots : ¬ Slice.len sl < layout.slots)
      (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
      (belowReassembly : layout.reassembly_bytes = core.num.Usize.MAX ∨ Slice.len re < layout.reassembly_bytes) :
      ArenasFitRun mem arenas layout false
  /-- The ICMP message arena is too small. -/
  | shortMessages {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4} {r6 : Slice routes.Route6} {sl : Slice reasm.Slot} {re : Slice U8} {ms : Slice icmp.Message}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (roomRoutes4 : ¬ Slice.len r4 < layout.routes4)
      (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
      (roomRoutes6 : ¬ Slice.len r6 < layout.routes6)
      (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref arenas.slots = ok sl)
      (roomSlots : ¬ Slice.len sl < layout.slots)
      (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
      (roomReassembly : ¬ (layout.reassembly_bytes = core.num.Usize.MAX ∨ Slice.len re < layout.reassembly_bytes))
      (messages : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref arenas.messages = ok ms)
      (belowMessages : Slice.len ms < layout.messages) :
      ArenasFitRun mem arenas layout false
  /-- The ICMP message octet arena is too small, or its octets do not fit a `usize`. -/
  | shortMessageBytes {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4} {r6 : Slice routes.Route6} {sl : Slice reasm.Slot} {re : Slice U8} {ms : Slice icmp.Message} {mb : Slice U8} {grows : Bool}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (roomRoutes4 : ¬ Slice.len r4 < layout.routes4)
      (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
      (roomRoutes6 : ¬ Slice.len r6 < layout.routes6)
      (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref arenas.slots = ok sl)
      (roomSlots : ¬ Slice.len sl < layout.slots)
      (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
      (roomReassembly : ¬ (layout.reassembly_bytes = core.num.Usize.MAX ∨ Slice.len re < layout.reassembly_bytes))
      (messages : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref arenas.messages = ok ms)
      (roomMessages : ¬ Slice.len ms < layout.messages)
      (grow : mem.MESSAGE_BYTES_GROW = ok grows)
      (messageBytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref arenas.message_bytes = ok mb)
      (belowMessageBytes : layout.messages_bytes = core.num.Usize.MAX ∨ Slice.len mb < if grows then layout.first_messages_bytes else layout.messages_bytes) :
      ArenasFitRun mem arenas layout false
  /-- The IPv4 path MTU cache arena is too small. -/
  | shortPathMtu4 {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4} {r6 : Slice routes.Route6} {sl : Slice reasm.Slot} {re : Slice U8} {ms : Slice icmp.Message} {mb : Slice U8} {p4 : Slice PathMtu4} {grows : Bool}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (roomRoutes4 : ¬ Slice.len r4 < layout.routes4)
      (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
      (roomRoutes6 : ¬ Slice.len r6 < layout.routes6)
      (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref arenas.slots = ok sl)
      (roomSlots : ¬ Slice.len sl < layout.slots)
      (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
      (roomReassembly : ¬ (layout.reassembly_bytes = core.num.Usize.MAX ∨ Slice.len re < layout.reassembly_bytes))
      (messages : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref arenas.messages = ok ms)
      (roomMessages : ¬ Slice.len ms < layout.messages)
      (grow : mem.MESSAGE_BYTES_GROW = ok grows)
      (messageBytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref arenas.message_bytes = ok mb)
      (roomMessageBytes : ¬ (layout.messages_bytes = core.num.Usize.MAX ∨ Slice.len mb < if grows then layout.first_messages_bytes else layout.messages_bytes))
      (pathMtu4 : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref arenas.path_mtu4 = ok p4)
      (belowPathMtu4 : Slice.len p4 < layout.path_mtu_entries.1) :
      ArenasFitRun mem arenas layout false
  /-- The IPv6 path MTU cache arena is too small. -/
  | shortPathMtu6 {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4} {r6 : Slice routes.Route6} {sl : Slice reasm.Slot} {re : Slice U8} {ms : Slice icmp.Message} {mb : Slice U8} {p4 : Slice PathMtu4} {p6 : Slice Pmtu6} {grows : Bool}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (roomRoutes4 : ¬ Slice.len r4 < layout.routes4)
      (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
      (roomRoutes6 : ¬ Slice.len r6 < layout.routes6)
      (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref arenas.slots = ok sl)
      (roomSlots : ¬ Slice.len sl < layout.slots)
      (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
      (roomReassembly : ¬ (layout.reassembly_bytes = core.num.Usize.MAX ∨ Slice.len re < layout.reassembly_bytes))
      (messages : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref arenas.messages = ok ms)
      (roomMessages : ¬ Slice.len ms < layout.messages)
      (grow : mem.MESSAGE_BYTES_GROW = ok grows)
      (messageBytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref arenas.message_bytes = ok mb)
      (roomMessageBytes : ¬ (layout.messages_bytes = core.num.Usize.MAX ∨ Slice.len mb < if grows then layout.first_messages_bytes else layout.messages_bytes))
      (pathMtu4 : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref arenas.path_mtu4 = ok p4)
      (roomPathMtu4 : ¬ Slice.len p4 < layout.path_mtu_entries.1)
      (pathMtu6 : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref arenas.path_mtu6 = ok p6)
      (belowPathMtu6 : ¬ (Slice.len p6 >= layout.path_mtu_entries.2)) :
      ArenasFitRun mem arenas layout false
  /-- Every arena is large enough. -/
  | fits {s4 : Slice Cidr4} {s6 : Slice Cidr6} {r4 : Slice routes.Route4} {r6 : Slice routes.Route6} {sl : Slice reasm.Slot} {re : Slice U8} {ms : Slice icmp.Message} {mb : Slice U8} {p4 : Slice PathMtu4} {p6 : Slice Pmtu6} {grows : Bool}
      (addresses4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref arenas.addresses4 = ok s4)
      (roomAddresses4 : ¬ Slice.len s4 < layout.addresses4)
      (addresses6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref arenas.addresses6 = ok s6)
      (roomAddresses6 : ¬ Slice.len s6 < layout.addresses6)
      (routes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref arenas.routes4 = ok r4)
      (roomRoutes4 : ¬ Slice.len r4 < layout.routes4)
      (routes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref arenas.routes6 = ok r6)
      (roomRoutes6 : ¬ Slice.len r6 < layout.routes6)
      (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref arenas.slots = ok sl)
      (roomSlots : ¬ Slice.len sl < layout.slots)
      (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
      (roomReassembly : ¬ (layout.reassembly_bytes = core.num.Usize.MAX ∨ Slice.len re < layout.reassembly_bytes))
      (messages : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref arenas.messages = ok ms)
      (roomMessages : ¬ Slice.len ms < layout.messages)
      (grow : mem.MESSAGE_BYTES_GROW = ok grows)
      (messageBytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref arenas.message_bytes = ok mb)
      (roomMessageBytes : ¬ (layout.messages_bytes = core.num.Usize.MAX ∨ Slice.len mb < if grows then layout.first_messages_bytes else layout.messages_bytes))
      (pathMtu4 : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref arenas.path_mtu4 = ok p4)
      (roomPathMtu4 : ¬ Slice.len p4 < layout.path_mtu_entries.1)
      (pathMtu6 : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref arenas.path_mtu6 = ok p6)
      (roomPathMtu6 : Slice.len p6 >= layout.path_mtu_entries.2) :
      ArenasFitRun mem arenas layout true

private theorem ok_ite (c : Bool) (a b : Usize) : (if c then ok a else ok b) = ok (if c then a else b) := by cases c <;> rfl

theorem arenas_fit_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (layout : memory.Layout)
    (b : Bool) (h : memory.Arenas.fit mem arenas layout = ok b) :
    ArenasFitRun mem arenas layout b := by
  unfold memory.Arenas.fit at h
  obtain ⟨s4, hs4, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases cs4 : Slice.len s4 < layout.addresses4
  · simp only [cs4, ↓reduceIte, ok.injEq] at h; subst h; exact .shortAddresses4 hs4 cs4
  simp only [cs4, ↓reduceIte] at h
  obtain ⟨s6, hs6, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases cs6 : Slice.len s6 < layout.addresses6
  · simp only [cs6, ↓reduceIte, ok.injEq] at h; subst h; exact .shortAddresses6 hs4 cs4 hs6 cs6
  simp only [cs6, ↓reduceIte] at h
  obtain ⟨r4, hr4, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases cr4 : Slice.len r4 < layout.routes4
  · simp only [cr4, ↓reduceIte, ok.injEq] at h; subst h; exact .shortRoutes4 hs4 cs4 hs6 cs6 hr4 cr4
  simp only [cr4, ↓reduceIte] at h
  obtain ⟨r6, hr6, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases cr6 : Slice.len r6 < layout.routes6
  · simp only [cr6, ↓reduceIte, ok.injEq] at h; subst h; exact .shortRoutes6 hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6
  simp only [cr6, ↓reduceIte] at h
  obtain ⟨sl, hsl, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases csl : Slice.len sl < layout.slots
  · simp only [csl, ↓reduceIte, ok.injEq] at h; subst h; exact .shortSlots hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl
  simp only [csl, ↓reduceIte] at h
  obtain ⟨re, hre, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases cre : layout.reassembly_bytes = core.num.Usize.MAX ∨ Slice.len re < layout.reassembly_bytes
  · simp only [Bool.or_eq_true, decide_eq_true_eq, cre, ↓reduceIte, ok.injEq] at h; subst h; exact .shortReassembly hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre
  simp only [Bool.or_eq_true, decide_eq_true_eq, cre, ↓reduceIte] at h
  obtain ⟨ms, hms, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases cms : Slice.len ms < layout.messages
  · simp only [cms, ↓reduceIte, ok.injEq] at h; subst h; exact .shortMessages hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms
  simp only [cms, ↓reduceIte] at h
  obtain ⟨grows, hgr, h⟩ := CodecMeaning.bind_eq_ok h
  rw [ok_ite, Std.bind_ok] at h
  obtain ⟨mb, hmb, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases cmb : layout.messages_bytes = core.num.Usize.MAX ∨
      Slice.len mb < if grows then layout.first_messages_bytes else layout.messages_bytes
  · simp only [cmb, ↓reduceIte, ok.injEq] at h
    subst h
    exact .shortMessageBytes hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms hgr hmb cmb
  simp only [cmb, ↓reduceIte] at h
  obtain ⟨p4, hp4, h⟩ := CodecMeaning.bind_eq_ok h
  rcases sizes : layout.path_mtu_entries with ⟨n4, n6⟩
  simp only [sizes] at h
  change (if Slice.len p4 < n4 then ok false else do
    let p6 ← mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref arenas.path_mtu6
    ok (decide (Slice.len p6 >= n6))) = ok b at h
  by_cases cp4 : Slice.len p4 < n4
  · simp only [cp4, ↓reduceIte, ok.injEq] at h
    subst h
    exact .shortPathMtu4 hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms hgr hmb cmb hp4 (by simpa [sizes] using cp4)
  simp only [cp4, ↓reduceIte] at h
  obtain ⟨p6, hp6, h⟩ := CodecMeaning.bind_eq_ok h
  by_cases cp6 : Slice.len p6 >= n6
  · simp only [cp6, decide_true, ok.injEq] at h
    subst h
    exact .fits hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms hgr hmb cmb hp4 (by simpa [sizes] using cp4) hp6 (by simpa [sizes] using cp6)
  · simp only [cp6, decide_false, ok.injEq] at h
    subst h
    exact .shortPathMtu6 hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms hgr hmb cmb hp4 (by simpa [sizes] using cp4) hp6 (by simpa [sizes] using cp6)

theorem arenas_fit_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (layout : memory.Layout)
    (b : Bool) (r : ArenasFitRun mem arenas layout b) :
    memory.Arenas.fit mem arenas layout = ok b := by
  cases r with
  | shortAddresses4 hs4 cs4 =>
    unfold memory.Arenas.fit
    simp only [hs4, cs4, Std.bind_ok, ↓reduceIte]
  | shortAddresses6 hs4 cs4 hs6 cs6 =>
    unfold memory.Arenas.fit
    simp only [hs4, cs4, hs6, cs6, Std.bind_ok, ↓reduceIte]
  | shortRoutes4 hs4 cs4 hs6 cs6 hr4 cr4 =>
    unfold memory.Arenas.fit
    simp only [hs4, cs4, hs6, cs6, hr4, cr4, Std.bind_ok, ↓reduceIte]
  | shortRoutes6 hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 =>
    unfold memory.Arenas.fit
    simp only [hs4, cs4, hs6, cs6, hr4, cr4, hr6, cr6, Std.bind_ok, ↓reduceIte]
  | shortSlots hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl =>
    unfold memory.Arenas.fit
    simp only [hs4, cs4, hs6, cs6, hr4, cr4, hr6, cr6, hsl, csl, Std.bind_ok, ↓reduceIte]
  | shortReassembly hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre =>
    unfold memory.Arenas.fit
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs4, cs4, hs6, cs6, hr4, cr4, hr6, cr6, hsl, csl, hre, cre, Std.bind_ok, ↓reduceIte]
  | shortMessages hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms =>
    unfold memory.Arenas.fit
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs4, cs4, hs6, cs6, hr4, cr4, hr6, cr6, hsl, csl, hre, cre, hms, cms, Std.bind_ok, ↓reduceIte]
  | shortMessageBytes hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms hgr hmb cmb =>
    unfold memory.Arenas.fit
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs4, cs4, hs6, cs6, hr4, cr4, hr6, cr6, hsl, csl, hre, cre, hms, cms, hgr, ok_ite, hmb, cmb, Std.bind_ok, ↓reduceIte]
  | @shortPathMtu4 _ _ _ _ _ _ _ _ p4 _ hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms hgr hmb cmb hp4 cp4 =>
    rcases sizes : layout.path_mtu_entries with ⟨n4, n6⟩
    rw [sizes] at cp4
    unfold memory.Arenas.fit
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs4, cs4, hs6, cs6, hr4, cr4, hr6, cr6, hsl, csl, hre, cre, hms, cms, hgr, ok_ite, hmb, cmb, hp4, sizes, Std.bind_ok, ↓reduceIte]
    change (if Slice.len p4 < n4 then ok false else do
      let p6 ← mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref arenas.path_mtu6
      ok (decide (Slice.len p6 >= n6))) = ok false
    simp only [cp4, ↓reduceIte]
  | @shortPathMtu6 _ _ _ _ _ _ _ _ p4 p6 _ hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms hgr hmb cmb hp4 cp4 hp6 cp6 =>
    rcases sizes : layout.path_mtu_entries with ⟨n4, n6⟩
    rw [sizes] at cp4 cp6
    unfold memory.Arenas.fit
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs4, cs4, hs6, cs6, hr4, cr4, hr6, cr6, hsl, csl, hre, cre, hms, cms, hgr, ok_ite, hmb, cmb, hp4, sizes, hp6, Std.bind_ok, ↓reduceIte]
    change (if Slice.len p4 < n4 then ok false else ok (decide (Slice.len p6 >= n6))) = ok false
    simp only [cp4, cp6, ↓reduceIte, decide_false]
  | @fits _ _ _ _ _ _ _ _ p4 p6 _ hs4 cs4 hs6 cs6 hr4 cr4 hr6 cr6 hsl csl hre cre hms cms hgr hmb cmb hp4 cp4 hp6 cp6 =>
    rcases sizes : layout.path_mtu_entries with ⟨n4, n6⟩
    rw [sizes] at cp4 cp6
    unfold memory.Arenas.fit
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs4, cs4, hs6, cs6, hr4, cr4, hr6, cr6, hsl, csl, hre, cre, hms, cms, hgr, ok_ite, hmb, cmb, hp4, sizes, hp6, Std.bind_ok, ↓reduceIte]
    change (if Slice.len p4 < n4 then ok false else ok (decide (Slice.len p6 >= n6))) = ok true
    simp only [cp4, cp6, ↓reduceIte, decide_true]

/-- Characterization of `memory::Arenas::fit` in terms of `ArenasFitRun`. -/
theorem arenas_fit_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (layout : memory.Layout)
    (b : Bool) :
    memory.Arenas.fit mem arenas layout = ok b ↔ ArenasFitRun mem arenas layout b :=
  ⟨arenas_fit_to_run mem arenas layout b, arenas_fit_of_run mem arenas layout b⟩

end IpEffect
