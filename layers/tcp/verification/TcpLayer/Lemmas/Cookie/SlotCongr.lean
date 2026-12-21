import TcpLayer.Effect.Tcp.PersistentListenerSlot
import TcpLayer.Effect.Cookie.CookieOf
import TcpLayer.Effect.Cookie.SentAt

/-! # The cookie reads of two hosts that read the same

`persistent_listener_slot` reads only the row count and the rows, and
`cookie_of` reads only the cookie key and when the last cookie was sent. Two
hosts that agree on those answer the same (`persistent_listener_slot_congr`,
`cookie_of_congr`): what a step reads of the host its clock step left, it
reads of the host the relation holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieCongr

variable {M Bf Rn Rw Ow : Type}

/-- Two hosts with the same row count and the same rows answer the same
persistent slot. -/
theorem persistent_listener_slot_congr {mem : memory.Memory M Bf Rn Rw Ow}
    {s1 s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network} {port : U16}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (rows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j)
    {out : Option Usize} (h : Tcp.persistent_listener_slot mem s1 network port = ok out) :
    Tcp.persistent_listener_slot mem s2 network port = ok out := by
  have skip : ∀ j, TcpEffect.SlotSkip mem s1.rows network port j →
      TcpEffect.SlotSkip mem s2.rows network port j := by
    intro j skip
    cases skip with
    | empty read => exact .empty ((rows j).trans read)
    | noPort read listener => exact .noPort ((rows j).trans read) listener
    | otherPort read listener other => exact .otherPort ((rows j).trans read) listener other
    | released read listener orphaned => exact .released ((rows j).trans read) listener orphaned
    | closed read listener kept state => exact .closed ((rows j).trans read) listener kept state
    | unbound read listener kept state bound =>
      exact .unbound ((rows j).trans read) listener kept state bound
  cases (TcpEffect.persistent_listener_slot_effect mem s1 network port out).mp h with
  | scan hc search =>
    refine (TcpEffect.persistent_listener_slot_effect mem s2 network port out).mpr
      (.scan (count.trans hc) ?_)
    cases search with
    | hit start below before hit =>
      cases hit with
      | holds read listener kept state bound =>
        exact .hit start below (fun j a b => skip j (before j a b))
          (.holds ((rows _).trans read) listener kept state bound)
    | none all => exact .none (fun j a b => skip j (all j a b))

/-- Two hosts with the same cookie key and the same last cookie time answer
the same `cookie_of`. -/
theorem cookie_of_congr {mem : memory.Memory M Bf Rn Rw Ow} {s1 s2 : Tcp M Bf Rn Rw Ow}
    {ends : conn.Ends} {seg : arrive.Seg} {now : U64} {r : Option (U16 × U32)}
    (cookies : s2.cookies = s1.cookies) (sentAt : s2.cookieSentAt = s1.cookieSentAt)
    (h : cookie.Tcp.cookie_of mem s1 ends seg now = ok r) :
    cookie.Tcp.cookie_of mem s2 ends seg now = ok r := by
  refine (TcpEffect.Cookie.cookie_of_effect mem s2 ends seg now r).mpr ?_
  cases (TcpEffect.Cookie.cookie_of_effect mem s1 ends seg now r).mp h with
  | noCookieSent never => exact .noCookieSent (sentAt.trans never)
  | wrongFlags sent flags => exact .wrongFlags (sentAt.trans sent) flags
  | tooOld sent flags old => exact .tooOld (sentAt.trans sent) flags old
  | noKey sent flags fresh noCodec => exact .noKey (sentAt.trans sent) flags fresh (cookies.trans noCodec)
  | validated sent flags fresh keyed validate =>
    exact .validated (sentAt.trans sent) flags fresh (cookies.trans keyed) validate
  | probed sent flags fresh keyed miss hit =>
    exact .probed (sentAt.trans sent) flags fresh (cookies.trans keyed) miss hit
  | invalid sent flags fresh keyed miss1 miss2 =>
    exact .invalid (sentAt.trans sent) flags fresh (cookies.trans keyed) miss1 miss2

end TcpLayerCookieCongr
