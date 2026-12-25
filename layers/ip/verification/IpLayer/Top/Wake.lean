import IpLayer.Effect.Ip.Wake

/-! # IP's wake against its timers -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- No ICMP message to send, no IPv4 identification to wait for, and the reassembly and resolution
timers after 0: the wake is after 0. -/
theorem wake_later (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (routes : IpEffect.RoutesReadable mem s.host)
    (icmp : s.host.icmp.len = 0#usize) (ident : s.host.ident4_wake = 0#u64) (want : 0 < s.host.want_wake.val)
    (reasm : 0 < s.reasm.earliest.val) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧ 0 < w.val := by
  obtain ⟨w, run, value⟩ := IpEffect.ip_wake_empty mem s routes (congrArg UScalar.val icmp)
  have none_ : IpEffect.identificationWake s.host.ident4_wake = U64.max := by rw [ident]; rfl
  have some_ : 0 < U64.max := by scalar_tac
  have later := IpEffect.routeEnd_later mem s.host
  exact ⟨w, run, by rw [value, none_]; omega⟩

/-- The wake is at or before the end of every static route that has not ended at IP's clock. -/
theorem wake_before_route_end (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {table4 : Slice routes.Route4} {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok table6)
    {w : U64} (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w) {ends : Nat}
    (route : (∃ row ∈ table4.val.take s.host.routes4_len.val, row.expires_at.val = ends) ∨
      ∃ row ∈ table6.val.take s.host.routes6_len.val, row.expires_at.val = ends)
    (after : s.host.now.val < ends) : w.val ≤ ends := by
  have before := IpEffect.ip_wake_le_routeEnd mem s (Or.inr ⟨⟨_, read4⟩, _, read6⟩) run
  rw [IpEffect.routeEnd_read read4 read6] at before
  refine before.trans (IpEffect.firstEnd_le ?_ after)
  rcases route with ⟨row, listed, rfl⟩ | ⟨row, listed, rfl⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem listed)
  · exact List.mem_append_right _ (List.mem_map_of_mem listed)

/-- No ICMP message to send, and the reassembly and resolution timers off: a time is before the wake
exactly when it is before the identification that waits and before the end of each static route that
has not ended at IP's clock. -/
theorem before_wake_iff (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {table4 : Slice routes.Route4} {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok table6)
    (icmp : s.host.icmp.len = 0#usize) (want : s.host.want_wake = core.num.U64.MAX)
    (reasm : s.reasm.earliest = core.num.U64.MAX) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧ ∀ t : Nat, t < w.val ↔
      t < (if s.host.ident4_wake.val = 0 then U64.max else min s.host.ident4_wake.val (U64.max - 1)) ∧
      (∀ route ∈ table4.val.take s.host.routes4_len.val,
        s.host.now.val < route.expires_at.val → t < route.expires_at.val) ∧
      ∀ route ∈ table6.val.take s.host.routes6_len.val,
        s.host.now.val < route.expires_at.val → t < route.expires_at.val := by
  obtain ⟨w, run, value⟩ := IpEffect.ip_wake_empty mem s (Or.inr ⟨⟨_, read4⟩, _, read6⟩) (congrArg UScalar.val icmp)
  refine ⟨w, run, fun t => ?_⟩
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  rw [value, want, reasm, top, IpEffect.routeEnd_read read4 read6, Nat.min_self, Nat.lt_min, Nat.lt_min,
    IpEffect.lt_firstEnd]
  simp only [IpEffect.identificationWake, IpEffect.routeEnds, List.forall_mem_append, List.forall_mem_map]
  exact ⟨fun ⟨⟨_, ends⟩, ident, _⟩ => ⟨ident, ends⟩, fun ⟨ident, ends⟩ =>
    have most : t < U64.max := by split at ident <;> omega
    ⟨⟨most, ends⟩, ident, most⟩⟩

#print axioms wake_later
#print axioms before_wake_iff
#print axioms wake_before_route_end

end IpLayerTop
