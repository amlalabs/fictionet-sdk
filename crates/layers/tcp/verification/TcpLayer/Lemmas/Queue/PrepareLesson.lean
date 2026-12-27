import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Queue.OwedKeeps

/-! # `prepare` preserves the pending path lesson -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {s t : Tcp M B E R O} {now : U64}

private theorem aside_owed_only (left : Option fictionet_interface_datagrams.TooBig × Bool) :
    TcpLayerQueue.OwedOnly mem fun s => aside s = left where
  frame := fun _ _ held _ _ _ same => same.trans held
  owe := fun owe held => (owe_with_ts_keeps_aside mem owe).trans held

/-- `prepare` preserves the pending path lesson. -/
theorem prepare_keeps_aside {o : Option (fictionet_core.layer.Header TcpLayerTopInv.Rd)}
    (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.prepare s now = ok (o, t)) : aside t = aside s := by
  replace run := (Tcp.layer_prepare_eq mem s now).symm.trans run
  obtain ⟨⟨_, _⟩, chosen, run⟩ := Library.bind_ok_inv run
  rw [← TcpLayerQueue.choose_len_keeps (aside_owed_only mem (aside s)) s now _ _ rfl chosen]
  walk_lesson with_reducible lesson_return

theorem prepare_keeps_lesson {o : Option (fictionet_core.layer.Header TcpLayerTopInv.Rd)}
    (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.prepare s now = ok (o, t)) : t.too_big = s.too_big :=
  congrArg Prod.fst (prepare_keeps_aside mem run)

end TcpEffect.PathLesson
