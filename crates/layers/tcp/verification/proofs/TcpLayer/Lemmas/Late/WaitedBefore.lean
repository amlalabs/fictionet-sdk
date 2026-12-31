import TcpLayer.Lemmas.Late.LogBefore
import TcpLayer.Lemmas.Late.RowBefore

/-! # Text that waited, in a reading of the first part of the log -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config config' : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {own own' cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
  {h h' : List LayerEv}

/-- `cs` reads `l ++ es`. There the text of `inc` waited from its log `start` on until the end of `l`, and `inc` is
still open. Then it waited so in the invariant's reading of `l`. -/
theorem waited_before
    (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu))
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (rel' : TcpTopRel mem laws config' key cookieKey deviceMtu s' (l ++ es) h')
    (reads' : HostReads (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) own' (tcpCookieTags cookieKey))
    (rows' : RowsInv mem laws config' key cookieKey deviceMtu s' own' (l ++ es))
    (reads : HostReads (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (l ++ es))) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (open_ : established inc.agreed inc.proto = true) {option : List Nat → Nat}
    (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) {before : List (Ev Msg)}
    (at_ : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, before))
    {n : Nat} (inside : n ≤ (subLog nm (toHostLog l)).length) {start : List (Ev Msg)}
    (began : current (cs nm) n = some (inc, start))
    (stood : StoodFrom (TextWaits inc.agreed) (entries before) (entries start).length) :
    ∃ inc₀ start₀, nm ∈ names (toHostLog l) ∧ current (own nm) n = some (inc₀, start₀) ∧
      current (own nm) (subLog nm (toHostLog l)).length = some (inc₀, inc₀.log) ∧ ended inc₀.proto = false ∧
      TookScale option inc₀.agreed inc₀.proto ∧
      StoodFrom (TextWaits inc₀.agreed) (entries inc₀.log) (entries start₀).length := by
  obtain ⟨_, _, inc₀, active, called, named₀, same, live₀, shift, size⟩ := row_log_before sizes reads₀ rows rel' reads' rows' reads
    named member live open_ first took at_ fun none_ => by
      have waits := stood.now.1.1
      rw [none_, Unsent.established (.inl rfl)] at waits
      cases waits
  replace reads₀ := sizes.reads reads₀
  have last₀ : (own nm).getLast? = some inc₀ := called ▸ active.2.2.1
  have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live
  have join : subLog nm (toHostLog (l ++ es)) = subLog nm (toHostLog l) ++ subLog nm (toHostLog es) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append]
  obtain ⟨front₁, front₂, tail, log₀, rfl, ⟨is₁, none₁⟩, ⟨is₂, none₂⟩, starts⟩ := log_before (reads₀.1 _ named₀)
    (join ▸ reads.1 _ named) (TcpLayerReceiveGives.stays_of_logged reads₀ rel.only_logged _)
    (join ▸ TcpLayerReceiveGives.stays_of_logged reads rel'.only_logged _)
    (rows.reopen_no_syn_data _ named₀) (rows.listen_start_clean _ named₀)
    (Uniq.listenClean_every_reading (reads'.1 _ named) (reads.1 _ named) (rows'.reopen_no_syn_data _ named)
      (rows'.listen_start_clean _ named))
    (rel.opened.first _) (join ▸ rel'.opened.first _)
    (Uniq.passiveFirst_of_hostRules reads₀.2 _) (join ▸ Uniq.passiveFirst_of_hostRules reads.2 _)
    (Uniq.activeNoPassiveIcmp_of_hostReads reads₀ named₀ (rel.opened.first _))
    (join ▸ Uniq.activeNoPassiveIcmp_of_hostReads reads named (rel'.opened.first _))
    (rel.opened.timer _) (join ▸ rel'.opened.timer _) last₀ last size live at_
  have member₀ := List.mem_of_getLast? last₀
  obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named₀).2.2.2.2.2.2.2.2 inc₀ member₀
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc member
  obtain ⟨-, rest, whole⟩ := Uniq.current_mem _ _ _ _ at_
  have parts₀ : entries inc₀.log = entries front₁ ++ entries tail := by rw [log₀, Uniq.entries_append]
  have proto₀ : inc₀.proto = proj (entries front₁ ++ entries tail) := congrArg proj parts₀
  rw [Uniq.entries_append] at same stood
  have along := views_along (proto₀ ▸ shift) (proto₀.symm.trans same) (none₁.trans none₂.symm) (fronts_view (parts₀ ▸ trace₀)
    (by rw [← whole, Uniq.entries_append, Uniq.entries_append, List.append_assoc] at trace; exact trace) is₁ is₂)
  have alike (i : Nat) (there : TextWaits inc.agreed (entries front₂ ++ (entries tail).take i)) :
      TextWaits inc₀.agreed (entries front₁ ++ (entries tail).take i) := by
    refine textWaits_alike (along i).1 ?_ there
    unfold queued written
    rw [SendStream.sendStream_append, SendStream.sendStream_append, none₁, none₂, (along i).2.sent]
  have now₀ := TcpLayerTopRecoverable.current_of_recReads_last (reads₀.1 _ named₀) last₀
  have took₀ : TookScale option inc₀.agreed inc₀.proto :=
    .of_first trace₀.events_ok (rows.first_values _ named₀ inc₀ member₀) first
  rcases starts _ _ inside began with ⟨more, rfl⟩ | ⟨i, rfl, began₀⟩
  · -- In its front a connection is not open.
    exfalso
    have waits := (stood.2 _ le_rfl stood.1).1.1
    have none_ := Unsent.of_front is₂ (entries start).length
    rw [Uniq.entries_append, List.append_assoc, List.take_left' rfl] at waits
    rw [Uniq.entries_append, List.take_left' rfl] at none_
    rw [none_.established] at waits
    cases waits
  · refine ⟨inc₀, _, named₀, began₀, now₀, live₀, took₀, ?_⟩
    rw [Uniq.entries_append, List.length_append] at stood ⊢
    exact parts₀ ▸ stood_along alike stood

end TcpLayerLate
