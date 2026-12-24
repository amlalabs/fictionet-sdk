import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # A connection that is over, or that its user ended, stays so

`NameShut mem s nm`: no row holds the connection `nm` with an open send side. For a name the log gave it says the same
as the log: the connection ended, or its user closed, aborted or released it (`NameShut.log`, `NameShut.of_reading`).
A call of the host keeps it (`NameShut.of_api`): only an OPEN opens a send side, and it gives the row a name above
those of the log.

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

/-- A name of the log that no open row has: its connection ended. -/
theorem unheld_connectionLog (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (named : tcpNameId nm ∈ HostForm.names (toHostLog (project l)))
    (free : ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation → row.incarnation.state = .Closed) :
    ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ended (proj (entries log)) = true := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have record := own.1 _ named
  obtain ⟨c, last⟩ : ∃ c, (cs (tcpNameId nm)).getLast? = some c := by
    obtain ⟨⟨c, rest, is, -⟩, -⟩ := record
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length record.2.2.2.2.2.1
  have now := length ▸ Uniq.current_last _ _ last
  refine ⟨cs, c, c.log, named, own, now, takes_first own rows (fun l => l.headD 0) (fun _ _ => rfl) _ named c _ now, ?_⟩
  refine (rows.1.closed_inc_ended _ named c (List.mem_of_getLast? last) ?_).1
  rintro ⟨i, row, slot, live, same, -⟩
  obtain rfl := tcpNameId_inj same
  exact live (free row slot rfl)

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

/-! ## What a call of the host keeps -/

theorem NameShut.of_holders (shut : NameShut mem before nm) (kept : HoldersKept mem before after) :
    NameShut mem after nm := fun row slot same => by
  obtain ⟨old, prior, held⟩ := kept.back _ row slot
  exact held.shut (shut old prior (held.generation.symm.trans same))

private theorem NameShut.of_but (shut : NameShut mem before nm) {place : Usize}
    (others : RowsKeptBut mem place before after)
    (here : ∀ row, SlotSome mem after place row → nm.row = place → row.generation = nm.generation →
      TcpEffect.SendShut row) : NameShut mem after nm := fun row slot same => by
  by_cases at_ : nm.row = place
  · exact here row (at_ ▸ slot) at_ same
  · obtain ⟨old, prior, held⟩ := others.back _ row at_ slot
    exact held.shut (shut old prior (held.generation.symm.trans same))

/-- A call of the application: an OPEN gives a name above those before. -/
theorem NameShut.of_call (shut : NameShut mem before nm) (below : nm.generation.val ≤ before.generation.val)
    {call answer} (rows : CallRows mem before after call answer) : NameShut mem after nm := by
  cases rows with
  | kept rows _ _ => exact shut.of_holders rows.holders
  | opened _ later others slot holder _ =>
    refine shut.of_but others fun row found _ same => ?_
    obtain rfl := SlotSome.unique found slot
    have : row.generation.val = _ := congrArg (·.1) holder
    rw [same] at this
    dsimp only at this
    omega
  | released _ _ others prior _ slot holder _ =>
    refine shut.of_but others fun row found at_ same => ?_
    obtain rfl := SlotSome.unique found slot
    exact holder.2.shut (shut _ (at_ ▸ prior) ((UScalar.eq_of_val_eq holder.2.generation).symm.trans same))

theorem NameShut.of_settle (laws : TcpStorageLaws mem) (shut : NameShut mem before nm)
    (numbered : nm.generation ≠ 0#u64) {at_ : Usize}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {did : Bool} (run : Tcp.settle mem before at_ = ok (did, after)) : NameShut mem after nm := by
  rcases settle_rows laws counted run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩
  · exact shut
  · exact shut.of_but cleared.others fun row slot _ same =>
      (numbered (same.symm.trans (cleared.fresh row slot).1)).elim

/-- Any call the host's table makes. -/
theorem NameShut.of_api (rel : TcpRel mem laws config key cookieKey deviceMtu before l h)
    (named : tcpNameId nm ∈ HostForm.names (toHostLog (project l))) (shut : NameShut mem before nm)
    {now : U64} {q : TcpSettleCall} {a : TcpSettleAnswer} {mtu : U32}
    (run : (tcpHostApiWithSettleOn mem mtu).call before now q = ok (a, after)) : NameShut mem after nm := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨positive, below⟩ := rows.rows.gen_mono nm.row nm.generation named
  have counted := rows.rows.count_ok.imp fun _ found => found.1
  match q with
  | .inl q =>
    obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact shut.of_call below (callRows_in_place laws counted made)
  | .inr (.inl at_) =>
    obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact shut.of_settle laws (fun zero => by rw [zero] at positive; exact absurd positive (by decide)) counted made
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨_, counted⟩ := counted
    exact shut.of_holders ((RowsKept.refl before).of_pull laws counted made).holders

end TcpTop
