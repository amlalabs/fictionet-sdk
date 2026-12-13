import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.ChooseLen
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # `Layer::prepare` keeps one row's path MSS

`Tcp::prepare` chooses a row (`choose_len_rel`) and reads its IP fields
(`tx_ip_fields`, `send_of_with`), never its path MSS: on two hosts whose
tables differ only in the path MSS of the row in slot `at_`
(`RowsPath`), it answers the same header, and the hosts it leaves differ in
the same way (`prepare_rel`). Native `layers/tcp/src`: no function the
prepare path calls reads `send_cold.path_mss` (only the SYN agreement
`send_mss_for` and the ICMP path reduction read it, neither reachable
from `prepare`).

`prepare_path`: setting the path MSS of the row in slot `at_` before
`prepare` gives the same header and the same host, with that row's path MSS
set (`rowsPath_set` makes such a table).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A bind of `row` on the two tables, by its three cases. -/
theorem relOk_rowRead {β β' : Type} {R : β → β' → Prop}
    {at_ : Usize} {pm : U64} {t t' : Rw} (h : RowsPath mem at_ pm t t') (j : Usize)
    {f : Option (conn.Conn Bf Rn) → Result β} {g : Option (conn.Conn Bf Rn) → Result β'}
    (hnone : RelOk R (f none) (g none))
    (hat : ∀ r, RelOk R (f (some r)) (g (some (setPath pm r))))
    (hother : ∀ r, RelOk R (f (some r)) (g (some r))) :
    RelOk R (Aeneas.Std.bind (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j) f)
      (Aeneas.Std.bind (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j) g) := by
  intro res hr
  obtain ⟨o, ho, hr⟩ := bind_ok_inv' hr
  rw [h.row j o ho, bind_ok]
  cases o with
  | none => exact hnone res hr
  | some r =>
    by_cases hj : j = at_
    · subst hj
      rw [Option.map_some, slotRow_at]
      exact hat r res hr
    · rw [Option.map_some, slotRow_ne pm hj]
      exact hother r res hr

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_rowRead (at_ := $ix) (pm := $pm) $mm ?_ _ ?_ (fun _ => ?_) (fun _ => ?_)); rows_close))

theorem prepare_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (hP : RowsPath mem at_ pm s.rows t')
    (now : U64) :
    RelOk (PairR mem at_ pm) (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now)
      (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem
        { s with rows := t' } now) := by
  rw [TcpEffect.Tcp.layer_prepare_eq, TcpEffect.Tcp.layer_prepare_eq]
  rel_run mem at_ pm

/-- Some table reads as `t`, the row in slot `at_` with its path MSS set to `pm`. -/
theorem rowsPath_set
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (at_ : Usize) (pm : U64) (t : Rw) : ∃ t', RowsPath mem at_ pm t t' := by
  obtain ⟨o, back, hr, hm⟩ := lawful.1 t at_
  have keep : ∀ j o', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok o' →
      j ≠ at_ → o'.map (slotRow at_ pm j) = o' := by
    intro j o' _ hj
    cases o' with
    | none => rfl
    | some c => rw [Option.map_some, slotRow_ne pm hj]
  cases o with
  | none =>
    refine ⟨t, rfl, fun j o' hj => ?_⟩
    by_cases e : j = at_
    · subst e
      rw [hr] at hj
      obtain rfl := ok_inj' hj
      exact hr
    · rw [keep j o' hj e]; exact hj
  | some r =>
    obtain ⟨hc, hrows⟩ := lawful.2.1 t at_ r back hm (setPath pm r)
    refine ⟨back (some (setPath pm r)), hc, fun j o' hj => ?_⟩
    rw [hrows j]
    by_cases e : j = at_
    · subst e
      rw [hr] at hj
      obtain rfl := ok_inj' hj
      simp only [↓reduceIte, Option.map_some, slotRow_at]
    · simp only [e, ↓reduceIte]
      rw [keep j o' hj e]; exact hj

/-- **`prepare` keeps one row's path MSS.** If `prepare` answers the header
`hd` and the host `s'` from the host `s`, then from `s` with the row in slot
`at_` read with its path MSS set to `pm` (any table `t₀` that reads so) it
answers the same header and `s'` with a table that reads as `s'`'s, the row
in slot `at_` with its path MSS set to `pm`. -/
theorem prepare_path
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {o : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (prep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (o, s'))
    (t₀ : Rw) (h₀ : RowsPath mem at_ pm s.rows t₀) :
    ∃ t₁, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem
        { s with rows := t₀ } now = ok (o, { s' with rows := t₁ }) ∧
      RowsPath mem at_ pm s'.rows t₁ := by
  obtain ⟨⟨o', s''⟩, run, ho, hs, hr⟩ := prepare_rel mem lawful s t₀ h₀ now _ prep
  dsimp only at ho hs hr
  subst ho
  refine ⟨s''.rows, ?_, hr⟩
  rw [run, ← hs]

end TcpLayerPrepareFrame
