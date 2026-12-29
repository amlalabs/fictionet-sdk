import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # A released row takes no SEND

On a host the open relation holds of, a row its application released is CLOSED, or its FIN is
queued or sent (`NamesOk.released`). So a row that refuses no SEND still has its owner. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
  {i : Usize} {row : conn.Conn Bf Rn}

/-- A released row is CLOSED, or past LISTEN with its FIN queued or sent. -/
theorem OpenResolutionRelWithSettle.released_shut
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (released : row.orphaned = true) : TcpEffect.SendShut row := by
  obtain ⟨_, _, base, named, _⟩ := related
  obtain ⟨_, _, rows, _⟩ := base.witness
  obtain ⟨_, counted, _⟩ := rows.1.count_ok
  exact named.released i row (slotSome_of_read laws ⟨_, counted⟩ place) released

/-- A row that refuses no SEND is not released. -/
theorem OpenResolutionRelWithSettle.owned_of_send
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (open_ : user.Conn.send_refusal row = ok none) : row.orphaned = false := by
  cases owner : row.orphaned with
  | false => rfl
  | true =>
    have over := related.released_shut place owner
    rw [TcpEffect.send_refusal_eq] at open_
    have accepts := Library.ok_inj open_
    unfold TcpEffect.SendShut TcpEffect.sendShut at over
    unfold TcpEffect.sendRefusal at accepts
    cases fin : row.incarnation.send.fin <;> cases state : row.incarnation.state <;> simp_all

#print axioms OpenResolutionRelWithSettle.released_shut
#print axioms OpenResolutionRelWithSettle.owned_of_send

end TcpLayerTopJoin
