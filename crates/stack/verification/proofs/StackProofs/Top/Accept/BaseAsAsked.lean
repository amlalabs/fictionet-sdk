import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.RunSettingsOne
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # The start model's base holds the settings asked for

For settings that are as asked (`MadeAsAsked`) and the start model (`InitialModel`): TCP's settings, the two
keys and the MTU are the base's with nothing assumed (`MadeAsAsked.base_tcp`, `MadeAsAsked.base_mtu`). UDP's facts
are the base's once UDP's configuration is (`MadeAsAsked.base_udpFacts`, at the offsets of this code).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

variable {start : PublicNetStart p state} {s : Settings} {m : PublicModel p}

/-- TCP's settings and the two keys are the base's. -/
theorem MadeAsAsked.base_tcp {o : Offsets} (asked : MadeAsAsked o start s) (initial : p.InitialModel start m) :
    s.tcp = m.base.tcpCfg ∧ s.tcpKey = m.base.tcpKey ∧ s.cookieKey = m.base.cookieKey :=
  ⟨asked.tcp.trans initial.tcpCfg.symm, asked.tcpKey.trans initial.tcpKey.symm,
    asked.cookieKey.trans initial.cookieKey.symm⟩

/-- The MTU is the base's: both are the device's, or the most the arenas take. -/
theorem MadeAsAsked.base_mtu {o : Offsets} (asked : MadeAsAsked o start s) (initial : p.InitialModel start m) :
    s.mtu = m.base.mtu := by
  obtain ⟨caps, most, capable, medium, arena, mtu, _⟩ := asked.device
  obtain ⟨caps', capable', used⟩ := initial.usedMtu
  cases Library.ok_inj (capable.symm.trans capable')
  obtain ⟨caps', _, _, _, capable', linked, _⟩ := initial.linkCfg
  cases Library.ok_inj (capable.symm.trans capable')
  have addressed := link_of_addressed linked
  obtain ⟨most', arena', mostVal⟩ := StackDifftest.arena_mtu_val p.R p.MB
  cases Library.ok_inj (arena.symm.trans arena')
  apply UScalar.eq_of_val_eq
  rw [mtu, used, medium, mostVal]
  unfold usedMtu deviceMtu
  generalize caps.medium = cm, start.address = given at addressed ⊢
  cases cm <;> cases given <;> first | (simp; done) | cases addressed rfl

/-- UDP's facts are the base's once its configuration is, at the offsets of this code. -/
theorem MadeAsAsked.base_udpFacts (asked : MadeAsAsked codeOffsets start s) (same : s.udpStart = m.base.udpCfg) :
    s.udpFacts = m.base.udpFacts := by
  have ours : UdpFactsOf codeOffsets m.base.udpCfg m.base.udpFacts := startSettings_udpFacts start m 0 0
  have theirs := asked.udpFacts
  rw [same] at theirs
  exact theirs.one ours

#print axioms MadeAsAsked.base_tcp
#print axioms MadeAsAsked.base_mtu
#print axioms MadeAsAsked.base_udpFacts

end StackAccept
