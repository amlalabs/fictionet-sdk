import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Top.Calls.PreparedSteps
import TcpLayer.Top.Calls.WithTurn

/-! # What `put_off_firsts` keeps of a related host -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {now : U64}

/-- The call is `prepare` and `deferred` in turn, each from a related host. What both keep, and what does not read the
turn, holds after it. -/
theorem TcpRel.put_off_firsts {P : Tcp M Bf Rn Rw Ow → Prop} (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : Tcp.put_off_firsts mem s now = ok after) (start : P s) (turned : ∀ {a turn}, P a → P { a with turn := turn })
    (prepare : ∀ {a b offer l h}, TcpRel mem laws config key cookieKey deviceMtu a l h → P a →
      (tcpTakes mem).LayerInst.prepare a now = ok (offer, b) → P b)
    (deferred : ∀ {a b c hd l h l' h'}, TcpRel mem laws config key cookieKey deviceMtu a l h →
      (tcpTakes mem).LayerInst.prepare a now = ok (some hd, b) → TcpRel mem laws config key cookieKey deviceMtu b l' h' →
      P b → (tcpTakes mem).LayerInst.deferred b now = ok c → P c) :
    (∃ l h, TcpRel mem laws config key cookieKey deviceMtu after l h) ∧ P after := by
  have ⟨held, _, kept⟩ := TcpEffect.put_off_firsts_ran mem (P := fun host =>
    (∃ l h, TcpRel mem laws config key cookieKey deviceMtu host l h) ∧ RowsKept mem s host ∧ P host) run
    ⟨⟨_, _, rel⟩, .refl _, start⟩
    (fun place ⟨⟨_, _, there⟩, rows, held⟩ =>
      ⟨⟨_, _, rel.with_turn there rows.count place⟩, rows.of_same_rows rfl, turned held⟩)
    (fun ⟨⟨_, _, there⟩, rows, held⟩ offered put =>
      have ⟨_, ready, next, _⟩ := there.prepare_deferred_steps offered put
      ⟨⟨_, _, next⟩, (rows.of_prepare (laws := laws) offered).of_deferred laws put,
        deferred there offered ready (prepare there held offered) put⟩)
    fun ⟨⟨_, _, there⟩, rows, held⟩ offered => ⟨⟨_, _, (there.prepare_steps offered).choose_spec.1⟩,
      rows.of_prepare (laws := laws) offered, prepare there held offered⟩
  exact ⟨held, kept⟩

end TcpTop
