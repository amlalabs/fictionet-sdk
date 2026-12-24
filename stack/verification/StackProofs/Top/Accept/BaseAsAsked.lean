import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.RunSettingsOne
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # The model's base holds the settings, at every state of a run

`BaseAsAsked s m`: six parts of the settings are the ones the model `m` has in its base. A step of the
model leaves its base as it was (`PublicModel.Follows.base`), so what holds of the start model holds of
the model at every state of the replay (`BaseAsAsked.step`, `BaseAsAsked.replay`).

At the start, for settings that are as asked (`MadeAsAsked`) and the start model (`InitialModel`): TCP's
settings, the two keys and the MTU are the base's with nothing assumed (`MadeAsAsked.base_tcp`,
`MadeAsAsked.base_mtu`). UDP's facts are the base's once UDP's configuration is
(`MadeAsAsked.base_udpFacts`, at the offsets of this code). That UDP's configuration is the base's is NOT
PROVED: the start theorem says what the model's facts are, not its configuration field by field. The
private lemma `baseAsAsked_of_udp` takes it as a hypothesis and is no proved fact.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- Six parts of the settings are the ones the model has in its base. -/
structure BaseAsAsked (s : Settings) (m : PublicModel p) : Prop where
  tcp : s.tcp = m.base.tcpCfg
  mtu : s.mtu = m.base.mtu
  tcpKey : s.tcpKey = m.base.tcpKey
  cookieKey : s.cookieKey = m.base.cookieKey
  udpStart : s.udpStart = m.base.udpCfg
  udpFacts : s.udpFacts = m.base.udpFacts

/-- A model with the same base holds the same. -/
theorem BaseAsAsked.same {s : Settings} {m next : PublicModel p} (asked : BaseAsAsked s m)
    (base : next.base = m.base) : BaseAsAsked s next := by
  obtain ⟨tcp, mtu, tcpKey, cookieKey, udpStart, udpFacts⟩ := asked
  constructor <;> rw [base] <;> assumption

/-- A step of the model keeps it. -/
theorem BaseAsAsked.step {s : Settings} {before after : p.State} {call : PublicCall p before after}
    {m next : PublicModel p} {seen : List (PublicObservation p)} (asked : BaseAsAsked s m)
    (valid : call.Valid p m next seen) : BaseAsAsked s next :=
  asked.same valid.follows.base

/-- A replay keeps it: it holds of the model at the end of every run from `m`. -/
theorem BaseAsAsked.replay {s : Settings} {before after : p.State} {calls : PublicTrace p before after}
    {m final : PublicModel p} {seen : List (PublicObservation p)} (asked : BaseAsAsked s m)
    (replay : PublicReplay p calls m final seen) : BaseAsAsked s final :=
  asked.same replay.follows.base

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
  obtain ⟨most', arena', mostVal⟩ := StackDifftest.arena_mtu_val p.R p.MB
  cases Library.ok_inj (arena.symm.trans arena')
  apply UScalar.eq_of_val_eq
  rw [mtu, used, medium, mostVal]
  unfold usedMtu deviceMtu
  cases caps.medium <;> cases start.address <;> simp

/-- UDP's facts are the base's once its configuration is, at the offsets of this code. -/
theorem MadeAsAsked.base_udpFacts (asked : MadeAsAsked codeOffsets start s) (same : s.udpStart = m.base.udpCfg) :
    s.udpFacts = m.base.udpFacts := by
  have ours : UdpFactsOf codeOffsets m.base.udpCfg m.base.udpFacts := startSettings_udpFacts start m 0 0
  have theirs := asked.udpFacts
  rw [same] at theirs
  exact theirs.one ours

/-- Not a proved fact: it waits for `udp`, that UDP's configuration in the settings is the model's (the
stack's start). -/
private theorem baseAsAsked_of_udp (asked : MadeAsAsked codeOffsets start s) (initial : p.InitialModel start m)
    (udp : s.udpStart = m.base.udpCfg) : BaseAsAsked s m :=
  have tcp := asked.base_tcp initial
  ⟨tcp.1, asked.base_mtu initial, tcp.2.1, tcp.2.2, udp, asked.base_udpFacts udp⟩

#print axioms BaseAsAsked.replay
#print axioms MadeAsAsked.base_tcp
#print axioms MadeAsAsked.base_mtu
#print axioms MadeAsAsked.base_udpFacts

end StackAccept
