import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.ChooseLen
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # `Layer::prepare` keeps one row's path MSS

`Tcp::prepare` chooses a row (`choose_len_rel`) and reads its IP fields
(`tx_ip_fields`, `send_of_with`), never its path MSS: on two hosts whose
tables differ only in the path MSS of the row in slot `at_`
(`RowsPath`), it answers the same header, and the hosts it leaves differ in
the same way (`prepare_rel`). Native `crates/layers/tcp/src`: no function the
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

theorem prepare_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (hP : RowsPath mem at_ pm s.rows t')
    (now : U64) :
    RelOk (PairR mem at_ pm) (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now)
      (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem
        { s with rows := t' } now) := by
  rintro ⟨header, after⟩ prep
  have step : ∀ {offered}, Tcp.choose_len mem s now = ok (offered, after) →
      ∃ t₁, Tcp.choose_len mem { s with rows := t' } now = ok (offered, { after with rows := t₁ }) ∧
        RowsPath mem at_ pm after.rows t₁ := by
    intro offered chosen
    obtain ⟨⟨_, after'⟩, run, same, host, path⟩ := choose_len_rel mem lawful s t' hP now _ chosen
    dsimp only at same host path
    subst same
    exact ⟨after'.rows, by rw [run, ← host], path⟩
  suffices ∃ t₁, TcpEffect.PrepareRun mem { s with rows := t' } now header { after with rows := t₁ } ∧
      RowsPath mem at_ pm after.rows t₁ by
    obtain ⟨t₁, run, path⟩ := this
    exact ⟨(header, { after with rows := t₁ }),
      (TcpEffect.Tcp.prepare_effect mem _ now _ _).mpr run, rfl, rfl, path⟩
  cases (TcpEffect.Tcp.prepare_effect mem s now _ _).mp prep with
  | quiet chosen => obtain ⟨t₁, run, path⟩ := step chosen; exact ⟨t₁, .quiet run, path⟩
  | nothing chosen prepared =>
    obtain ⟨t₁, run, path⟩ := step chosen; exact ⟨t₁, .nothing run prepared, path⟩
  | reset chosen prepared first request =>
    obtain ⟨t₁, run, path⟩ := step chosen
    exact ⟨t₁, .reset run prepared ((TcpEffect.Tcp.owed_at_congr mem rfl rfl _).trans first) request, path⟩
  | gone chosen prepared read =>
    obtain ⟨t₁, run, path⟩ := step chosen
    exact ⟨t₁, .gone run prepared (path.row _ _ read), path⟩
  | @row _ slot _ _ _ _ _ chosen prepared read fields request =>
    obtain ⟨t₁, run, path⟩ := step chosen
    have read' := path.row _ _ read
    refine ⟨t₁, ?_, path⟩
    by_cases here : slot = at_
    · rw [here, Option.map_some, slotRow_at, ← here] at read'
      exact .row run prepared read' fields request
    · rw [Option.map_some, slotRow_ne pm here] at read'
      exact .row run prepared read' fields request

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
    {o : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
    (prep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (o, s'))
    (t₀ : Rw) (h₀ : RowsPath mem at_ pm s.rows t₀) :
    ∃ t₁, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem
        { s with rows := t₀ } now = ok (o, { s' with rows := t₁ }) ∧
      RowsPath mem at_ pm s'.rows t₁ := by
  obtain ⟨⟨o', s''⟩, run, ho, hs, hr⟩ := prepare_rel mem lawful s t₀ h₀ now _ prep
  dsimp only at ho hs hr
  subst ho
  refine ⟨s''.rows, ?_, hr⟩
  rw [run, ← hs]

end TcpLayerPrepareFrame
