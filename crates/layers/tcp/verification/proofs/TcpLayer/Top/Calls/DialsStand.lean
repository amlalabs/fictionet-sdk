import TcpLayer.Effect.RowKept.User.Consume
import TcpLayer.Effect.RowKept.User.SendWrittenUrgent
import TcpLayer.Lemmas.NoHangs.Fixed.HeldTextWaits
import TcpLayer.Lemmas.NoHangs.Fixed.Resolution
import TcpLayer.Lemmas.NoHangs.Fixed.RunTimers
import TcpLayer.Top.Calls.DialsNumbered
import TcpLayer.Top.Calls.FirstPollNumbers
import TcpLayer.Top.Calls.NewHost
import TcpLayer.Top.Calls.RunTimers
import TcpLayer.Top.Join.TimersRun
import TcpLayer.Top.Wake.TextRunTimers

/-! # The dials stand through what a composition does to the host

`DialsStand` through the calls that are not of `KeepsLog`: `held_text_waits`, `run_timers` and the two calls on a
lookup. And `DialsMarked` through a host whose rows are stored in another way, or written in place. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s₀ s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {now : U64}

/-- After `held_text_waits`, which takes the mark away, no open dial is without a number. -/
theorem DialsStand.of_held_text_waits (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (run : Tcp.held_text_waits mem s now = ok s') :
    DialsStand mem laws config key cookieKey deviceMtu s' l h := by
  refine stand.same rel (fun i row slot => ?_) fun _ _ => .of_holders (RunsKept.of_held_text_waits laws run).holders
  obtain ⟨old, prior, kept⟩ := kept_back (held_text_waits_kept laws run (Nat.zero_le _) (.refl _)) i row slot
  obtain ⟨passive, dials⟩ := stand.marked i old prior
  refine ⟨kept.listens passive, fun due => ⟨?_, fun state => ?_⟩⟩
  · exact (kept.dial passive due).elim (·.1) fun ⟨was, nothing, _⟩ => nothing (dials was).1
  · exact (numbered_of_held rel stand.marked run slot (by rw [show row.state = _ from state]; nofun) due.symm).elim

theorem DialsStand.of_run_timers (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (run : Tcp.run_timers mem s now = ok s') :
    DialsStand mem laws config key cookieKey deviceMtu s' l h := by
  have marks := dials_marked_keeps (mem := mem) (laws := laws) (memoryOf := fun _ => none) (config := config) (key := key)
    (cookieKey := cookieKey) (deviceMtu := deviceMtu) id
  obtain ⟨_, _, _, letGo, putOff, told, kept⟩ := run_timers_kept laws run
  have ⟨⟨_, _, drained⟩, marked⟩ := (rel.unblocked letGo).put_off_firsts (P := DialsMarked mem) putOff
    (marks.unblocked rel stand.marked letGo) id (fun rel marked => marks.prepare rel marked) marks.deferred
  have aside := (TcpEffect.PathLesson.unblocked_keeps_aside mem told).trans
    ((put_off_firsts_keeps_aside putOff).trans (TcpEffect.PathLesson.unblocked_keeps_aside mem letGo))
  exact stand.same rel ((marks.unblocked drained marked told).of_kept (kept _)
    (congrArg Prod.snd ((run_timers_keeps_aside run).trans aside.symm))) fun _ _ =>
    .of_holders (RowsKept.of_run_timers laws run).fronts.holders

theorem DialsStand.of_failed (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {token : U128}
    (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok s') :
    DialsStand mem laws config key cookieKey deviceMtu s' l h :=
  stand.same rel (stand.marked.of_kept (.of_failed laws (.refl _) run) (failed_keeps_mark run)) fun _ _ =>
    .of_holders (RunsKept.of_failed laws run).holders

theorem DialsStand.of_waiting (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {l₀ : List TcpSettleEv} {h₀ : List LayerEvSettle}
    (rel₀ : TcpRel mem laws config key cookieKey deviceMtu s₀ l₀ h₀)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s)) {named : Tcp M Bf Rn Rw Ow} {token : U128}
    (waits : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok named)
    (run : (tcpTakes mem).LayerInst.deferred named now = ok s') :
    DialsStand mem laws config key cookieKey deviceMtu s' l h :=
  stand.same rel (stand.marked.of_waiting rel₀ prep waits run) fun _ _ =>
    .of_holders ((RunsKept.of_marked laws waits).trans (.of_deferred laws run)).holders

theorem DialsStand.of_unblocked (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (run : (tcpTakes mem).LayerInst.unblocked s = ok s') :
    DialsStand mem laws config key cookieKey deviceMtu s' l h :=
  (dials_stand_keeps (memoryOf := fun _ => none) id).unblocked rel stand run

/-- A host with the same rows and the same mark. -/
theorem DialsStand.of_rows (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (rows : s'.rows = s.rows)
    (mark : s'.text_untimed = s.text_untimed) : DialsStand mem laws config key cookieKey deviceMtu s' l h :=
  stand.same rel (fun i row ⟨n, slot⟩ => mark ▸ stand.marked i row ⟨n, rows ▸ slot⟩) fun _ _ =>
    .of_holders (RunsKept.of_rows rows).holders

/-- Rows that read the same, whatever way they are stored. -/
theorem DialsMarked.of_rows_agree (marked : DialsMarked mem s) {rows : Rw}
    (same : Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows) :
    DialsMarked mem { s with rows } := fun i row ⟨n, counted, inside, read⟩ =>
  marked i row ⟨n, same.count.symm.trans counted, inside, (same.row i).symm.trans read⟩

/-- Octets written in the free room of a send ring. -/
theorem DialsMarked.of_rows_held (marked : DialsMarked mem s) {rows : Rw}
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows) : DialsMarked mem { s with rows } := by
  rintro i _ ⟨n, counted, inside, read⟩
  obtain ⟨old, prior, _, rfl, -⟩ := held.back i _ read
  exact marked i old ⟨n, held.count.symm.trans counted, inside, prior⟩

/-- A write on a row of the table that opens nothing and sends nothing. -/
theorem DialsMarked.of_write (marked : DialsMarked mem s) (laws : TcpStorageLaws mem) {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (kept : RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst default row' row) (written : s'.rows = back (some row'))
    (mark : s.text_untimed = true → s'.text_untimed = true) : DialsMarked mem s' :=
  marked.of_rows mark (RowsRel.of_write laws place written (fun _ => .refl) (.of_kept kept.number kept.mark id id)).back

/-- A row that was cleared is closed, and nothing was sent on it. -/
theorem cleared_row {bR bM eR eM} {old row : conn.Conn Bf Rn}
    (clear : conn.Conn.reset_closed_in_place bR bM eR eM old = ok row) :
    row.incarnation.state = .Closed ∧ SentNothing row :=
  have reset := TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ _ _ clear
  have unsent : row.send.max = row.send.iss := by simp only [reset]
  ⟨reset.1, (congrArg UScalar.val unsent).le⟩

/-- The rows of a new host are CLOSED, and nothing was sent on them. -/
private theorem DialsMarked.of_new (laws : TcpStorageLaws mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} (made : Tcp.new mem config arenas key = ok (some s)) : DialsMarked mem s := by
  obtain ⟨⟨n, counted, -⟩, -, -, ⟨table, reset, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  obtain ⟨after, cleared⟩ := TcpLayerTopStart.reset_rows_spec laws.rows counted reset
  rintro i row ⟨m, counts, inside, read⟩
  obtain rfl := Library.ok_inj (counts.symm.trans after)
  obtain ⟨_, _, clear⟩ := cleared i inside row read
  obtain ⟨closed, unsent⟩ := cleared_row clear
  exact ⟨fun state => (nomatch closed.symm.trans state), fun _ => ⟨unsent, fun state => nomatch closed.symm.trans state⟩⟩

/-- A new host, with the key of its cookies and any device MTU. -/
theorem DialsMarked.of_installed (laws : TcpStorageLaws mem) {config : memory.Config}
    {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize} (made : Tcp.new mem config arenas key = ok (some s))
    (installed : TcpLayerTopStart.InstallsCookieKey mem s s' cookieKey) {mtu : U32} :
    DialsMarked mem { s' with device_mtu := mtu } := by
  obtain ⟨-, -, -, ⟨_, -, fresh⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  have same := TcpLayerTopStart.installs_eq installed (by rw [fresh]) (by rw [fresh])
  have marked : DialsMarked mem s := .of_new laws made
  rw [same]
  exact marked

end TcpTop
