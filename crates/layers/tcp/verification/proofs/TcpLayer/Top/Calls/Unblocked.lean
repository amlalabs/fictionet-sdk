import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Top.Calls.WaitsBelow

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- Unblocking TCP preserves the pending path lesson, whether a report is owed, and the clock's microseconds. -/
theorem unblocked_keeps_reports {M B Rn Rw O : Type} (mem : memory.Memory M B Rn Rw O)
    {s next : Tcp M B Rn Rw O}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok next) :
    next.too_big = s.too_big ∧ next.reports_owed = s.reports_owed ∧ next.micros = s.micros := by
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · rw [TcpEffect.Tcp.clear_deferred_eq] at run
    simp only [lift, bind_ok] at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
    · cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
  · cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩

/-- Unblocking TCP preserves the pending path lesson. -/
theorem unblocked_keeps_too_big {M B Rn Rw O : Type} (mem : memory.Memory M B Rn Rw O)
    {s next : Tcp M B Rn Rw O}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok next) :
    next.too_big = s.too_big :=
  (unblocked_keeps_reports mem run).1

/-- Where nothing waits for the layer below, letting go changes nothing. -/
theorem unblocked_same {M B Rn Rw O : Type} {mem : memory.Memory M B Rn Rw O} {s next : Tcp M B Rn Rw O}
    (none_ : Tcp.waits_below mem s = ok false)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok next) : next = s := by
  rw [TcpEffect.Tcp.layer_unblocked_eq, Library.ok_inj none_] at run
  exact (Library.ok_inj run).symm

end TcpTop
