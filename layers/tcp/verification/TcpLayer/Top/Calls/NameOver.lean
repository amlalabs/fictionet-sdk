import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # A connection that is over, or that its user ended, stays so

`NameShut mem s nm`: no row holds the connection `nm` with an open send side. For a name the log gave it says the same
as the log: the connection ended, or its user closed, aborted or released it (`NameShut.log`, `NameShut.of_reading`).
`NameClosed mem s nm` says that it ended. A call of the host keeps both (`NameKept.of_api`): only an OPEN opens a send
side, and it gives the row a name above those of the log.

RFC 9293 3.10.4 to 3.10.6: after CLOSE, ABORT or the end of the connection "connection closing" or "connection does not
exist" is all that a SEND is answered. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s before after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName}

theorem ConnectionLog.mono {P Q : Inc Msg → List (Ev Msg) → Prop}
    (log : ConnectionLog config key cookieKey deviceMtu l nm P) (weaker : ∀ c log, P c log → Q c log) :
    ConnectionLog config key cookieKey deviceMtu l nm Q := by
  obtain ⟨cs, c, log, named, reads, now, first, holds⟩ := log
  exact ⟨cs, c, log, named, reads, now, first, weaker c log holds⟩

/-- Each row that has the name is CLOSED, or its FIN is queued or sent. -/
def NameShut (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) : Prop :=
  ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation → TcpEffect.SendShut row

/-- Each row that has the name is CLOSED. For a name of the log its connection ended (`unheld_connectionLog`). -/
def NameClosed (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) : Prop :=
  ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation → row.incarnation.state = .Closed

/-- A name of the log that no row holds with an open send side: its connection ended, or its user ended it. -/
theorem NameShut.log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (named : tcpNameId nm ∈ HostForm.names (toHostLog (project l))) (shut : NameShut mem s nm) :
    ConnectionLog config key cookieKey deviceMtu l nm fun _ log =>
      ended (proj (entries log)) = true ∨ userEndedLog log = true := by
  by_cases held : ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧ row.incarnation.state ≠ .Closed
  · obtain ⟨row, slot, same, open_⟩ := held
    refine open_connectionLog rel slot.choose_spec.2.2 same open_ fun cs c log _ _ _ _ _ closed _ _ => .inr ?_
    exact userEnded_true_of_close (closed.mp ((shut row slot same).resolve_left open_).2)
  · refine (unheld_connectionLog rel named fun row slot same => ?_).mono fun _ _ => .inl
    by_contra open_
    exact held ⟨row, slot, same, open_⟩

/-- A connection that ended, or that its user ended, in a reading of the log: no row holds its name with an open
send side. -/
theorem NameShut.of_reading (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log))
    (over : ended (proj (entries log)) = true ∨ userEndedLog log = true) : NameShut mem s nm := fun row slot same => by
  by_cases closed : row.incarnation.state = .Closed
  · exact .inl closed
  have read := slot.choose_spec.2.2
  obtain ⟨-, -, all⟩ := open_row_core rel read same closed
  obtain ⟨c', log', now', going, -, -, closes, -, noEnd⟩ := all cs reads
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now'.symm.trans now))
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  cases owner : row.orphaned with
  | true => exact names.released nm.row row slot owner
  | false =>
    have fin : row.incarnation.send.fin ≠ .None := fun none_ => by
      rw [going, userEnded_false_of_open none_ closes (noEnd owner)] at over
      simp at over
    exact .inr ⟨fun listens_ => fin ((rows.rows.pre_sync_clean nm.row row slot).2.1 listens_).1, fin⟩

/-- A connection that ended, in a reading of the log: each row that has its name is CLOSED. -/
theorem NameClosed.of_reading (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log))
    (over : ended (proj (entries log)) = true) : NameClosed mem s nm := fun _ slot same => by
  by_contra open_
  exact nomatch (open_row_going rel slot.choose_spec.2.2 same open_ cs reads c log now).symm.trans over

/-! ## What a call of the host keeps -/

/-- Each row that has the name after a step had it before. A send side that was over stays over, and a CLOSED row
stays CLOSED. -/
def NameKept (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) (nm : TcpName) : Prop :=
  ∀ row, SlotSome mem after nm.row row → row.generation = nm.generation →
    ∃ old, SlotSome mem before nm.row old ∧ old.generation = nm.generation ∧
      (TcpEffect.SendShut old → TcpEffect.SendShut row) ∧
      (old.incarnation.state = .Closed → row.incarnation.state = .Closed)

theorem NameKept.shut (kept : NameKept mem before after nm) (shut : NameShut mem before nm) :
    NameShut mem after nm := fun row slot same =>
  let ⟨old, prior, named, stays, _⟩ := kept row slot same
  stays (shut old prior named)

theorem NameKept.closed (kept : NameKept mem before after nm) (closed : NameClosed mem before nm) :
    NameClosed mem after nm := fun row slot same =>
  let ⟨old, prior, named, _, stays⟩ := kept row slot same
  stays (closed old prior named)

theorem NameKept.refl (s : Tcp M Bf Rn Rw Ow) : NameKept mem s s nm := fun row slot same =>
  ⟨row, slot, same, id, id⟩

theorem NameKept.trans {mid : Tcp M Bf Rn Rw Ow} (first : NameKept mem before mid nm)
    (second : NameKept mem mid after nm) : NameKept mem before after nm := fun row slot same =>
  let ⟨_, slot₁, same₁, shut₁, closed₁⟩ := second row slot same
  let ⟨old, slot₀, same₀, shut₀, closed₀⟩ := first _ slot₁ same₁
  ⟨old, slot₀, same₀, shut₁ ∘ shut₀, closed₁ ∘ closed₀⟩

private theorem had_before {old row : conn.Conn Bf Rn} (held : HeldAs old row)
    (prior : SlotSome mem before nm.row old) (same : row.generation = nm.generation) :
    ∃ old, SlotSome mem before nm.row old ∧ old.generation = nm.generation ∧
      (TcpEffect.SendShut old → TcpEffect.SendShut row) ∧
      (old.incarnation.state = .Closed → row.incarnation.state = .Closed) :=
  ⟨old, prior, held.generation.symm.trans same, held.shut, held.closed⟩

theorem NameKept.of_holders (kept : HoldersKept mem before after) : NameKept mem before after nm :=
  fun row slot same =>
    let ⟨_, prior, held⟩ := kept.back _ row slot
    had_before held prior same

/-- A call of the application: an OPEN gives a name above those before. -/
theorem NameKept.of_call (below : nm.generation.val ≤ before.generation.val) {call answer}
    (rows : CallRows mem before after call answer) : NameKept mem before after nm := fun row slot same => by
  cases rows with
  | kept rows _ _ => exact NameKept.of_holders rows.holders row slot same
  | @opened at_ _ _ _ later others opened holder _ =>
    by_cases here : nm.row = at_
    · obtain rfl := SlotSome.unique (here ▸ slot) opened
      have : row.generation.val = _ := congrArg (·.1) holder
      rw [same] at this
      dsimp only at this
      omega
    · obtain ⟨_, prior, held⟩ := others.back _ row here slot
      exact had_before held.toHeldAs prior same
  | @released who old _ _ _ others prior _ left holder _ =>
    by_cases here : nm.row = who.row
    · obtain rfl := SlotSome.unique (here ▸ slot) left
      exact ⟨old, here ▸ prior, (UScalar.eq_of_val_eq holder.2.generation).symm.trans same, holder.2.shut,
        holder.2.closed⟩
    · obtain ⟨_, prior, held⟩ := others.back _ row here slot
      exact had_before held.toHeldAs prior same

theorem NameKept.of_settle (laws : TcpStorageLaws mem) (numbered : nm.generation ≠ 0#u64) {at_ : Usize}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {did : Bool} (run : Tcp.settle mem before at_ = ok (did, after)) : NameKept mem before after nm := by
  rcases settle_rows laws counted run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩
  · exact .refl _
  intro row slot same
  by_cases here : nm.row = at_
  · exact (numbered (same.symm.trans (cleared.fresh row (here ▸ slot)).1)).elim
  · obtain ⟨_, prior, held⟩ := cleared.others.back _ row here slot
    exact had_before held.toHeldAs prior same

/-- Any call the host's table makes. -/
theorem NameKept.of_api (rel : TcpRel mem laws config key cookieKey deviceMtu before l h)
    (named : tcpNameId nm ∈ HostForm.names (toHostLog (project l)))
    {now : U64} {q : TcpSettleCall} {a : TcpSettleAnswer} {mtu : U32}
    (run : (tcpHostApiWithSettleOn mem mtu).call before now q = ok (a, after)) : NameKept mem before after nm := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨positive, below⟩ := rows.rows.gen_mono nm.row nm.generation named
  have counted := rows.rows.count_ok.imp fun _ found => found.1
  match q with
  | .inl q =>
    obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_call below (callRows_in_place laws counted made)
  | .inr (.inl at_) =>
    obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_settle laws (fun zero => by rw [zero] at positive; exact absurd positive (by decide)) counted made
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨_, counted⟩ := counted
    exact .of_holders ((RowsKept.refl before).of_pull laws counted made).holders

end TcpTop
