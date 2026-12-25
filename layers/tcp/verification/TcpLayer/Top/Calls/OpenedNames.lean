import LayerTcpAcceptance.SettledGone
import TcpLayer.Lemmas.Calls.PastListen
import TcpLayer.Top.Calls.ActiveLog
import TcpLayer.Top.Calls.CallsAnswered
import TcpLayer.Top.Calls.RowStatus

/-! # The OPEN of a name

An OPEN gives its name once, so it is the first event of the record (`TcpRel.record_starts`), and a name that a step
answers with is that of an OPEN of the step (`TcpRel.given_of_named`). A step without a call, as a poll, answers with none
(`TcpRel.unnamed_of_no_call`).

`OpenedActively`: the OPEN of the name was active. No step makes it so of a name the log has
(`TcpRel.opened_before`), and a step does of a new name only where the active OPEN crossed in it and was answered with
the name (`TcpRel.active_open_crossed`). A connection in SYN-SENT was opened actively
(`TcpRel.openedActively_of_synSent`): "the active OPEN" sends the SYN (RFC 9293 3.10.1). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAcceptance
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace TcpTop

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' xs : List LayerEvSettle} {nm : TcpName}

/-- A log entry that took or gave something stands for itself in the log with settlements. -/
theorem base_of_project {es : List TcpSettleEv} {e : CallsEv Msg} (inside : e ∈ project es) {a : Above} (asks : e.above = [a]) :
    .base e ∈ es := by
  obtain ⟨x, member, base⟩ := List.mem_flatMap.mp inside
  cases x with
  | base _ => obtain rfl := List.mem_singleton.mp base; exact member
  | settleFlush _ _ _ => obtain rfl := List.mem_singleton.mp base; cases asks
  | _ => cases base

/-- A setting reads as no OPEN and no SEND. -/
theorem asked_of_setting (setting : fictionet_interface_streams.tcp.TcpSetting) :
    match tcpSettingAsk setting with
    | .openActive .. | .send .. => False
    | _ => True := by
  cases setting with
  | HopLimit limit =>
    cases limit with
    | Default => trivial
    | Set v => by_cases zero : v.val = 0 <;> simp [tcpSettingAsk, zero]
  | KeepAliveMs ms => by_cases off : ms.val = U64.max <;> simp only [tcpSettingAsk, off, ↓reduceIte]
  | _ => trivial

theorem TcpRel.record_starts (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {id : Nat}
    {x : Tagged Msg} (member : x ∈ subLog id (toHostLog (project es))) (opened : x.ev.isOpen = true) :
    subLog id (toHostLog (project l)) = [] := by
  obtain ⟨-, _, base, -⟩ := rel'
  obtain ⟨cs, own, -⟩ := base.witness
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp member
  have whole : (subLog id (toHostLog (project (l ++ es))))[(subLog id (toHostLog (project l))).length + j]? = some x := by
    rw [project_append, subLog_hostLog_append, List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left, at_]
  have first := Uniq.open_index_zero (own.1 _ (mem_names_of_conn_mem (Uniq.mem_subLog (List.mem_of_getElem? whole))))
    (base.open_first _) (Uniq.passiveFirst_of_hostRules own.2 _) whole opened
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right first)

theorem TcpRel.given_of_named (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) {out : List U8}
    (named : .up (.answer (.inl (.Named nm, out))) ∈ xs) : NameGiven (project es) (tcpNameId nm) := by
  refine nameGiven_of_named ?_
  have crossed_ : Told.answer (.inl (.Named nm, out)) ∈ ups xs := List.mem_filterMap.mpr ⟨_, named, rfl⟩
  obtain ⟨i, inside, is⟩ := List.getElem_of_mem crossed_
  have up := (crossed rel rel').2
  have reads := (List.forall₂_iff_get.mp up).2 i inside (up.length_eq ▸ inside)
  simp only [List.get_eq_getElem, is] at reads
  obtain ⟨x, member, at_⟩ := List.mem_flatMap.mp (List.getElem_mem (up.length_eq ▸ inside))
  generalize (es.flatMap (tcpForm config key cookieKey deviceMtu).up)[i]'(up.length_eq ▸ inside) = u at reads at_
  cases u with
  | base u =>
    obtain rfl : u = _ := reads
    cases x with
    | base e =>
      obtain ⟨_, inside, same⟩ := List.mem_map.mp at_
      cases same
      exact List.mem_flatMap.mpr ⟨e, List.mem_flatMap.mpr ⟨_, member, List.mem_singleton.mpr rfl⟩, inside⟩
    | pullReport _ => obtain ⟨_, _, same⟩ := List.mem_map.mp at_; cases same
    | _ => cases List.mem_singleton.mp at_
  | _ => cases reads

/-- What reads as a call of the program or a refusal of it crossed. -/
theorem crossed_of_took {ask : Above} : ∀ (xs done : List LayerEvSettle),
    .base ask ∈ tookAbove tcpReadingWithSettle done xs →
      ∃ w, .above w ∈ xs ∧ tcpReadingWithSettle.above [] w = .base ask
  | [], _, took => nomatch took
  | x :: xs, _, took => by
    rcases List.mem_append.mp took with here | later
    · cases x with
      | above w => exact ⟨w, List.mem_cons_self .., (List.mem_singleton.mp here).symm⟩
      | _ => cases here
    · obtain ⟨w, inside, reads⟩ := crossed_of_took xs _ later
      exact ⟨w, List.mem_cons_of_mem _ inside, reads⟩

/-- A step in which the program made no call answers with no name. -/
theorem TcpRel.unnamed_of_no_call (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ q, .above (.call (.inl q)) ∉ xs) (out : List U8) : .up (.answer (.inl (.Named nm, out))) ∉ xs := by
  intro named
  obtain ⟨⟨a, asked, opens⟩, -⟩ := opened_of_nameGiven (config := config) (key := key) (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) (rel.given_of_named rel' named)
  rw [(crossed rel rel').1] at asked
  obtain ⟨w, crossed, reads⟩ := crossed_of_took _ _ asked
  cases w with
  | unit rq _ | request rq => cases rq
  | refusal _ => cases reads; cases opens
  | call q =>
    rcases q with q | _ | _
    · exact none_ q crossed
    · cases reads
    · cases reads

/-- The record of the name begins with an active OPEN. -/
def OpenedActively (l : List TcpSettleEv) (nm : TcpName) : Prop :=
  ∃ x ∈ subLog (tcpNameId nm) (toHostLog (project l)), ∃ t la b r, x.ev = .entry (.user t (.openActive la b r))

theorem TcpRel.opened_before (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (known : tcpNameId nm ∈ names (toHostLog (project l))) (opened : OpenedActively (l ++ es) nm) :
    OpenedActively l nm := by
  obtain ⟨x, member, t, la, b, r, is⟩ := opened
  rw [project_append, subLog_hostLog_append] at member
  refine (List.mem_append.mp member).elim (⟨x, ·, t, la, b, r, is⟩) fun added => ?_
  have none_ := rel'.record_starts added (by rw [is]; rfl)
  exact (subLog_ne_nil _ known none_).elim

/-- What reads as an active OPEN is one. -/
private theorem active_of_read {c : TcpHostCall} {data : Slice U8} {id : Nat} {la b r}
    (is : tcpReading.above [] (.call (c, data)) = .call id (.openActive la b r) ∨
      ∃ o, tcpReading.above [] (.call (c, data)) = .opens o (.openActive la b r)) :
    ∃ row la lp ra rp, c = .OpenActive row la lp ra rp := by
  cases c with
  | OpenActive row la lp ra rp => exact ⟨row, la, lp, ra, rp, rfl⟩
  | Set _ setting =>
    rcases is with is | ⟨_, is⟩
    · injection is with _ is
      exact (is ▸ asked_of_setting setting).elim
    · cases is
  | _ => rcases is with is | ⟨_, is⟩ <;> cases is

theorem TcpRel.active_open_crossed (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (answered : CallsAnswered xs)
    {out : List U8} (named : .up (.answer (.inl (.Named nm, out))) ∈ xs) (opened : OpenedActively (l ++ es) nm) :
    ∃ a b row la lp ra rp, ∃ data : Slice U8, ∃ out, xs = a ++ .above (.call (.inl (.OpenActive row la lp ra rp, data))) ::
      .up (.answer (.inl (.Named nm, out))) :: b := by
  obtain ⟨⟨pair, opens, _⟩, member, t, la, b, r, rfl⟩ := opened
  rw [project_append, subLog_hostLog_append] at member
  rcases List.mem_append.mp member with before | added
  · obtain ⟨_, first, isOpen⟩ := rel.given_of_named rel' named
    rw [rel'.record_starts first isOpen] at before
    cases before
  obtain ⟨_, inside, at_⟩ := mem_subLog_hostLog added
  obtain rfl := List.mem_singleton.mp (host_of_open at_ rfl)
  obtain ⟨above, up⟩ := crossed rel rel'
  obtain ⟨ask, asks, isActive⟩ : ∃ ask, CallsEv.above (.host (.conn (tcpNameId nm) ⟨pair, opens, .entry (.user t
      (.openActive la b r))⟩) : CallsEv Msg) = [ask] ∧
      (ask = .call (tcpNameId nm) (.openActive la b r) ∨ ∃ o, ask = .opens o (.openActive la b r)) := by
    cases opens with
    | none => exact ⟨_, rfl, .inl rfl⟩
    | some o => exact ⟨_, rfl, .inr ⟨o, rfl⟩⟩
  obtain ⟨before, ⟨c, data⟩, ⟨x, out'⟩, after, rfl, reads, told⟩ :=
    answer_of_call answered above up (base_of_project inside asks) asks rfl
  obtain ⟨row, la', lp, ra, rp, rfl⟩ := active_of_read (reads ▸ isActive)
  obtain rfl : x = .Named nm := by
    cases x with
    | Named _ => injection told with same; rw [tcpNameId_inj same]
    | Refused _ => rcases told with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ <;> cases same
    | _ => obtain ⟨_, same⟩ := told; cases same
  exact ⟨before, after, row, la', lp, ra, rp, data, out', rfl⟩

theorem TcpRel.openedActively_of_synSent (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (sent : row.incarnation.state = .SynSent) : OpenedActively l nm := by
  obtain ⟨cs, c, log, inNames, reads, now, -, going⟩ := active_connectionLog (P := fun _ _ => True) rel read named
    (by rw [sent]; exact nofun) fun _ _ _ _ _ => trivial
  obtain ⟨-, state⟩ := open_row_state rel (fun is => nomatch sent.symm.trans is) read named (by rw [sent]; exact nofun)
    reads now
  rw [sent] at state
  have record := reads.1 _ inNames
  obtain ⟨inside, rfl⟩ := TcpLayerRowAsLog.current_is_last record now
  obtain ⟨t, la, b, r, asked⟩ : ∃ t la b r, Entry.user t (.openActive la b r) ∈ entries c.log := by
    rcases state with phase_ | ⟨-, asked⟩
    · obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c inside
      refine (TcpLayerCalls.past_listen_of_phase trace (by rw [phase_]; decide)).resolve_left fun syn => ?_
      unfold phase at phase_
      rw [syn] at phase_
      split at phase_ <;> cases phase_
    · obtain ⟨e, member, is⟩ := List.any_eq_true.mp asked
      cases e with
      | user t call => cases call <;> first | exact ⟨_, _, _, _, member⟩ | cases is
      | _ => cases is
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨x, told, is⟩ := TcpLayerRowAsLog.user_told record k c at_ asked
  exact ⟨x, told, t, la, b, r, is⟩

end TcpTop

#print axioms TcpTop.TcpRel.given_of_named
#print axioms TcpTop.TcpRel.unnamed_of_no_call
#print axioms TcpTop.TcpRel.opened_before
#print axioms TcpTop.TcpRel.active_open_crossed
#print axioms TcpTop.TcpRel.openedActively_of_synSent
