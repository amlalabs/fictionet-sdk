import FictionetLayerTcp
import StorageLaws
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Seat.Swap
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Effect.Tcp.Seat
import TcpLayer.Lemmas.Cookie.Tag

/-! # `Tcp::seat` keeps the invariant

`seat_keeps`: seating a row whose buffers fit the configuration's layout
(`memory::row_fits`) keeps `TcpTopInvPlus`, with the log and what crossed
unchanged. The row is cleared to CLOSED (`reset_closed_in_place`) and put into
an empty place (`Places::place`); a refused row leaves the host as it was.
A row whose receive buffer has another window scale than the layout's is not
covered: the RFC reading of the host's rows assumes one scale.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopStart

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSeat

variable {cookieKey : Option TcpCookieKey}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem seat_keeps {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {r : core.result.Result Unit (conn.Conn Bf Rn)}
    (places : Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (fits : ∃ lay, memory.layout config = ok lay ∧
      memory.row_fits mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row lay = ok true)
    (run : Tcp.seat mem s at_ row = ok (r, s'))
    [noCookie : NoCookieKey cookieKey] :
    TcpTopInvPlus mem laws config key cookieKey s' l h := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨lay, hlay, hfits⟩ := fits
  simp only [TcpEffect.Tcp.seat_eq] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  split at run
  · obtain rfl := (Prod.mk.inj (ok_inj run)).2
    exact H
  · obtain ⟨row1, hres, run⟩ := bind_ok_inv run
    obtain ⟨⟨rr, t⟩, hplace, run⟩ := bind_ok_inv run
    obtain rfl := (Prod.mk.inj (ok_inj run)).2
    have fresh : InitialRowFacts laws config row1 :=
      initialRowFacts_of_reset laws hlay (row_fits_spec (bufLaw laws) (runsLaw laws) hfits) hres
    cases rr with
    | Ok u =>
      obtain ⟨empty, count, rows⟩ := places.1 s.rows at_ row1 t (by cases u; exact hplace)
      exact swap_keeps t s.prepared H count
        (fun j x hx => by
          rw [rows j] at hx
          by_cases hj : j = at_
          · simp only [hj, ↓reduceIte] at hx
            obtain rfl := Option.some.inj (ok_inj hx)
            exact Or.inr fresh
          · simp only [hj, ↓reduceIte] at hx
            exact Or.inl hx)
        (fun j x hx => by
          by_cases hj : j = at_
          · subst hj; rw [empty] at hx; cases ok_inj hx
          · exact Or.inl (by rw [rows j]; simp only [hj, ↓reduceIte]; exact hx))
    | Err x =>
      obtain rfl := places.2.1 s.rows at_ row1 x t hplace
      exact H

#print axioms seat_keeps

end TcpLayerSeat
