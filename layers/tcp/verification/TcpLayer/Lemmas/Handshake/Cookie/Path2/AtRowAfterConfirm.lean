import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Handshake.Cookie.SeatedGate
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded

/-!
# The row's take after the confirm hook, at any key

`take_general` runs the confirm hook `open_cookie_listener` on the row the
lookup named, then the row takes the segment (`TcpLayerTakeGeneral.AtRow` on
the host the hook left). The hook leaves the host as it was, or seats the
connection a cookie confirmation stood for on a LISTEN row (RFC 4987 §3.6).
A seated row is SYN-RECEIVED and owes no reset for the confirmation
(`seated_no_owed_reset`), so its take is never refused on a full owed ring and
hands nothing to a listener: the segment reaches that slot.

`atRow_after_confirm`: the hook left the host as it was, or the take answered
`Arrived.Row` at the slot the lookup named.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- After the confirm hook on slot `at_`, the hook left the host as it was, or
the row's take answered `Row at_`. -/
theorem atRow_after_confirm {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (buf : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {s s3 s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {syns : Syns} {ce : Bool} {eff : U64} {r : Arrived}
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ net decoded sg syns eff 0#u32 = ok s3)
    (atRow : TcpLayerTakeGeneral.AtRow mem s3 at_ net bytes decoded sg ce eff 0#u32 r s') :
    s3 = s ∨ r = .Row at_ := by
  have run := TcpEffect.open_cookie_listener_to_run mem confirm
  cases run with
  | noKey _ => exact .inl rfl
  | flags _ _ => exact .inl rfl
  | noRow _ _ _ => exact .inl rfl
  | notListen _ _ _ _ => exact .inl rfl
  | noCookie _ _ _ _ _ _ => exact .inl rfl
  | noRoute _ _ _ _ _ _ _ => exact .inl rfl
  | synIgnored _ _ _ _ _ _ _ _ => exact .inl rfl
  | vacant _ _ slot _ _ _ _ _ slotMut =>
    exfalso
    obtain ⟨o, b, read, write⟩ := rows.1 s.rows at_
    rw [slot] at read
    obtain rfl := Library.ok_inj read
    rw [slotMut] at write
    cases (Prod.mk.inj (Library.ok_inj write)).1
  | @seated codec row listener accepted seatedRow ends peerMss peerIsn back free sent key bits slot state
      readEnds cookie route _ slotMut acceptSyn room seatIss synAckEnd =>
    right
    have same : listener = row := by
      obtain ⟨o, b, read, write⟩ := rows.1 s.rows at_
      rw [slot] at read
      obtain rfl := Library.ok_inj read
      rw [slotMut] at write
      exact Option.some.inj (Prod.mk.inj (Library.ok_inj write)).1
    subst same
    have read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        (back (some (TcpEffect.cookieSynAckSent seatedRow sent eff))) at_ =
          ok (some (TcpEffect.cookieSynAckSent seatedRow sent eff)) := by
      have := ((rows.2.1 _ _ _ _ slotMut (TcpEffect.cookieSynAckSent seatedRow sent eff)).2 at_)
      simpa using this
    obtain ⟨synRecv, -⟩ := TcpLayerCookieSeated.seated_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst buf state acceptSyn seatIss synAckEnd
    have noReset := TcpLayerCookieSeatedAck.seated_no_owed_reset_with_mtu buf state acceptSyn seatIss
      synAckEnd bits (s := { s with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent eff)) })
      read
    have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem
      { s with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent eff)) } at_ net
      decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss 0#u32 _ read
      (by rw [synRecv]; nofun)
    have noOpening : TcpEffect.synResetWithoutDevice mem
        { s with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent eff)) } at_ sg
        decoded.options.mss = ok false := by
      rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem _ at_ _ sg decoded.options.mss read
        (by rw [synRecv]; nofun)]
      simp only [synRecv, Bool.and_false]
    cases atRow with
    | refused handoff' _ _ wouldReset =>
      rw [handoff] at handoff'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff')
      rw [show TcpLayerTakeGeneral.handoffSlot none at_ = at_ from rfl, noReset] at wouldReset
      cases Library.ok_inj wouldReset
    | refusedSyn handoff' _ _ _ wouldReset =>
      rw [handoff] at handoff'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff')
      rw [show TcpLayerTakeGeneral.handoffSlot none at_ = at_ from rfl,
        TcpEffect.syn_would_owe_reset_at_zero, noOpening] at wouldReset
      cases Library.ok_inj wouldReset
    | taken handoff' _ _ _ _ =>
      rw [handoff] at handoff'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj handoff')
      rfl

end TcpLayerCookieListenSplit
