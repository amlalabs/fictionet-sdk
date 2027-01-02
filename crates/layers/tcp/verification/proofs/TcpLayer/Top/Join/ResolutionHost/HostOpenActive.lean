import TcpLayer.Lemmas.RowsInvPlus.Host.FlushResets
import TcpLayer.Top.Join.ResolutionHost.HostOpen
import TcpLayer.Lemmas.Walk

/-! # Active OPEN takes its place or keeps the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- An active OPEN takes its place after the resets of its pair went to the queue. -/
private theorem opened_active (laws : TcpStorageLaws mem) {s s1 after : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {now g : U64} {at_ : Usize} {ends : conn.Ends} {mtu : U32} {call} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (flush : Tcp.flush_resets_first mem s at_ ends true = ok s1)
    (next : s1.generation + 1#u64 = ok g)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ = ok (some old, back))
    (opened : user.Conn.open_active_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst old ends now g mtu = ok (.Ok (), row))
    (written : after.rows = back (some row))
    (owed : (after.owed, after.owed_start, after.owed_len) = (s1.owed, s1.owed_start, s1.owed_len)) :
    CallRows mem s after call (.Named { row := at_, generation := g }) := by
  have named := (TcpEffect.open_active_with_mtu_named opened).2 _ rfl
  have gone := TcpLayerTopRowsInvPlusHost.ResetsGone.of_flush laws flush
  have pair : row.ends = ends := congrArg (·.2.1) named
  exact .of_open laws (rowsKept_flush_resets_first laws flush) next select written (congrArg (·.1) named)
    (TcpEffect.open_active_with_mtu_listening opened) (TcpEffect.open_active_with_mtu_front opened) (gone.own laws)
    (congrArg (·.2.2) named) (fun _ _ _ slot => pair ▸ gone.pair laws slot)
    (fun _ => pair ▸ (TcpEffect.flush_resets_first_marks flush).imp fun _ run => ⟨s1, run, owed⟩) rfl counted

theorem callRows_host_open_active_with_markers (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {now : U64} {at_ : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16} {mtu : U32}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer} {call}
    (run : Tcp.host_open_active mem s now at_ (la, lp) (ra, rp) mtu = ok (x, s')) :
    CallRows mem s s' call x ∧ CallWaitersKept mem s s' := by
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' (first
    | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
       exact ⟨.of_rowsKept (.refl _) (fun _ _ named => by cases named) (fun _ _ taken => by cases taken), .of_rows rfl⟩)
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))
  all_goals
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨kept, gen, count, stable⟩ := flush_resets_first_frame laws (by assumption)
    first
    | exact ⟨.of_rowsKept (kept.trans (.of_vacant laws (by assumption) rfl))
        (fun _ _ named => by cases named) (fun _ _ taken => by cases taken),
        .after_stable stable gen (.of_rows (laws.rows.2.2.2 _ _ _ (by assumption)))⟩
    | exact ⟨opened_active laws counted (by assumption) (by assumption) (by assumption) (by assumption) rfl (by rfl),
        .of_open laws stable gen (by assumption) (by assumption) rfl
          (congrArg (·.1) ((TcpEffect.open_active_with_mtu_named (by assumption)).2 _ rfl))⟩
    | have same := (TcpEffect.open_active_with_mtu_named (by assumption)).1 _ rfl
      exact ⟨.of_rowsKept (kept.trans
        (.of_write laws (by assumption) rfl (.of_waiter (TcpEffect.Keeps.of_eq same))))
        (fun _ _ named => by cases named) (fun _ _ taken => by cases taken),
        .after_stable stable gen (.of_write laws (by assumption) rfl
          fun _ _ => congrArg (·.incarnation.wait_v6) same)⟩

theorem callRows_host_open_active (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {now : U64} {at_ : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16} {mtu : U32}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer} {call}
    (run : Tcp.host_open_active mem s now at_ (la, lp) (ra, rp) mtu = ok (x, s')) :
    CallRows mem s s' call x :=
  (callRows_host_open_active_with_markers laws counted run).1

end TcpLayerTopJoin
