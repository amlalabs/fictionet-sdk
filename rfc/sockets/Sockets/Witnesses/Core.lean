import Sockets.Witnesses.Fixtures

section

namespace Sockets.Examples
open ByteStream
theorem passive_finished : Finished cfg passiveLog := by
  refine ⟨_, .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil
    (Step.bindOk (by decide) (by decide) (by simp [State.Room, cfg, State.init])))
    (Step.namedListen rfl rfl (by decide)))
    (Step.openedWaiting rfl rfl rfl))
    (Step.acceptNow rfl rfl rfl (by decide)))
    (Step.tcpEvent rfl))
    (Step.deliverEvent rfl))
    (Step.tcpClosed rfl))
    (Step.deliverClosed rfl), ?_⟩
  intro s c w held h
  by_cases hs : s = (1 : Nat) <;> simp_all [State.freeSlot, upd, State.init, State.give]

theorem active_finished : Finished cfg activeLog := by
  refine ⟨_, .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc
    (.snoc (.snoc .nil
    (Step.openUnspecified rfl))
    (Step.openOk rfl (by simp [State.Room, cfg, State.init])))
    (Step.namedOpen rfl (by decide) (by decide)))
    (Step.tcpOpened rfl))
    (Step.deliverOpened rfl))
    (Step.statusOk ⟨rfl, rfl⟩ (by simp)))
    (Step.statusAnswer rfl))
    (Step.tcpWritable rfl))
    (Step.deliverWritable rfl))
    (Step.streamOk ⟨rfl, rfl⟩ rfl))
    (Step.streamGone ?gone))
    (Step.tcpClosed rfl))
    (Step.deliverClosed rfl), ?_⟩
  case gone =>
    rintro ⟨s, w, held, ⟨hc, hr⟩, hw⟩
    simp only [upd] at hc hr
    simp at hc
    subst hc
    simp at hr
    exact hw hr.1.symm
  intro s c w held h
  by_cases hs : s = (1 : Nat) <;> simp_all [State.freeSlot, upd, State.init, State.give]

theorem udp_finished : Finished cfg udpLog := by
  refine ⟨_, .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil
    Step.udpCall) Step.udpGives) Step.udpGives) Step.udpCall) Step.udpGives) Step.udpCall)
    Step.udpGives, ?_⟩
  intro s c w held h
  simp [State.init] at h

end Sockets.Examples

end
