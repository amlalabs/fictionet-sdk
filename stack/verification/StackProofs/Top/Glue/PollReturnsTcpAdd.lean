import StackProofs.Top.Glue.PollReturnsTcpClose
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptionsReach

/-! # `add_tcp` returns while the table counts its named sockets, and `options` while the stored
times fit

`add_tcp` adds one to the count of named sockets. The count is at most the number of named entries,
and the entry it takes was free, so the sum fits. `TcpEntriesCounted` says it, and
`TcpTableSettingsFit` that every stored number of milliseconds fits a `Duration`. `PublicReached`
carries neither. `PollReturnsTcpTable` shows that every public call keeps both. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

private def isNamed (entry : sockets.TcpEntry) : Bool :=
  match entry.state with
  | .Named => true
  | .Free | .Leaving => false

private theorem isNamed_iff (entry : sockets.TcpEntry) : isNamed entry = true ↔ entry.state = .Named := by
  unfold isNamed
  cases entry.state <;> simp

private abbrev tcpNamed (entries : List sockets.TcpEntry) : Nat := entries.countP isNamed

private theorem tag_of_returns (set generation : U32) : ∃ tag, sockets.tag_of set generation = ok tag := by
  unfold sockets.tag_of
  simp only [lift, Std.bind_ok]
  obtain ⟨_, shifts, _, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 set) (y := 32#i32) (by decide) (by decide))
  simp only [shifts, Std.bind_ok]
  exact ⟨_, rfl⟩

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

private theorem add_loop_returns (set : U32) (rows : Usize) : ∀ (left : Nat) (table : p.TE) (count at_ : Usize),
    rows.val - at_.val ≤ left →
    (∃ entries, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table = ok entries ∧
      count.val ≤ tcpNamed entries.val) →
    ∃ r, sockets.tcp.TcpSockets.add_loop p.tcp table count set rows at_ = ok r := by
  intro left
  induction left with
  | zero =>
    intro table count at_ bound _
    rw [sockets.tcp.TcpSockets.add_loop.eq_def, ite_eq_right (by
      intro less; change at_.val < rows.val at less; omega)]
    exact ⟨_, rfl⟩
  | succ left ih =>
    intro table count at_ bound ⟨entries, reads, counted⟩
    rw [sockets.tcp.TcpSockets.add_loop.eq_def]
    split
    · rename_i less
      have less : at_.val < rows.val := less
      obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have closer : rows.val - next.val ≤ left := by rw [sum]; change rows.val - (at_.val + 1) ≤ left; omega
      obtain ⟨entries', back, reads', borrow, written⟩ := p.storage.tcpEntries table
      obtain rfl := Library.ok_inj (reads.symm.trans reads')
      simp only [borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
      have unchanged : ∀ kept, kept.length = entries.length → kept.val = entries.val → ∃ r,
          sockets.tcp.TcpSockets.add_loop p.tcp (back kept) count set rows next = ok r := fun kept length same =>
        ih _ _ _ closer ⟨kept, written kept length, by rw [same]; exact counted⟩
      cases found : entries[at_]? with
      | none =>
        simp only [adds, Std.bind_ok]
        exact unchanged _ (by simp [Slice.length]) (by rw [Slice.set_opt_val_eq, list_set_opt_none])
      | some entry =>
        simp only [adds, Std.bind_ok]
        have rewritten : ((entries.set_opt at_ (some entry)).val : List sockets.TcpEntry) = entries.val := by
          rw [Slice.set_opt_val_eq, list_set_opt_some]
          rw [slice_getElem?_eq_val] at found
          obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
          rw [← same, List.set_getElem_self]
        have skips := unchanged (entries.set_opt at_ (some entry)) (by simp [Slice.length]) rewritten
        cases state : entry.state with
        | Named | Leaving => simpa [state] using skips
        | Free =>
          simp only [Std.bind_ok, ↓reduceIte]
          split
          · rename_i young
            have young : entry.generation.val < U32.max := by
              have : entry.generation.val < core.num.U32.MAX.val := young
              simpa [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits] using this
            obtain ⟨generation, ages, _⟩ := Library.ok_of_spec
              (U32.add_spec (x := entry.generation) (y := 1#u32) (by change entry.generation.val + 1 ≤ U32.max; omega))
            obtain ⟨tag, tags⟩ := tag_of_returns set generation
            rw [slice_getElem?_eq_val] at found
            obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
            have free : count.val < entries.val.length := by
              refine Nat.lt_of_le_of_lt counted (Nat.lt_of_le_of_ne List.countP_le_length fun all => ?_)
              have := (isNamed_iff _).mp (List.countP_eq_length.mp all _ (List.getElem_mem inside))
              rw [same, state] at this
              cases this
            have most : entries.val.length ≤ Usize.max := entries.property
            obtain ⟨more, counts, moreVal⟩ := Library.ok_of_spec (Usize.add_spec (x := count) (y := 1#usize) (by
              change count.val + 1 ≤ Usize.max; omega))
            simp only [ages, tags, counts, Std.bind_ok]
            obtain ⟨row, rowAt⟩ : ∃ row, sockets.row_u32 at_ = ok row := by
              unfold sockets.row_u32
              simp only [lift, Std.bind_ok]
              split <;> exact ⟨_, rfl⟩
            simp only [rowAt, Std.bind_ok]
            cases row with
            | none =>
              refine ih _ _ _ closer ⟨_, written _ (by simp [Slice.length]), ?_⟩
              rw [Slice.set_opt_val_eq, list_set_opt_some, tcpNamed, List.countP_set inside, moreVal]
              have old : isNamed entries.val[at_.val] = false := by rw [same]; simp only [isNamed, state]
              rw [old, show isNamed { sockets.TcpEntry.EMPTY with tag, generation, state := .Named } = true from rfl]
              exact Nat.add_le_add_right counted 1
            | some _ => exact ⟨_, rfl⟩
          · exact skips
    · exact ⟨_, rfl⟩

theorem PublicReached.addTcp_returns (reached : PublicReached p before m)
    (counted : TcpEntriesCounted p.tcp before.sockets.tcp) : (PublicAsk.addTcp : PublicAsk p).Returns before := by
  obtain ⟨rows, counts⟩ := reached.tcpLive.count
  obtain ⟨entries, reads, tagged, unnamed⟩ := counted.read
  obtain ⟨⟨answer, table, count⟩, run⟩ := add_loop_returns (p := p) before.sockets.tcp.set rows _
    before.sockets.tcp.entries before.sockets.tcp.count 0#usize (Nat.le_refl _) ⟨entries, reads, by
      rw [tagged]
      refine List.countP_mono_left fun entry inside tag => ?_
      simp only [decide_eq_true_eq] at tag
      rw [isNamed_iff]
      by_contra other
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem inside
      obtain ⟨index, at_⟩ := slice_index_usize entries lt
      exact tag (unnamed index _ (by rw [slice_getElem?_eq_val, at_, List.getElem?_eq_getElem lt]) other)⟩
  refine ⟨answer, { before.sockets with tcp := { before.sockets.tcp with entries := table, count } }, ?_⟩
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory
  simp only [Std.bind_ok, show layer.Rows.count _ before.sockets.tcp.host.rows = ok rows from counts, run,
    uncurry_apply_pair]

theorem PublicAsk.tcpOptions_returns (fit : TcpTableSettingsFit p.tcp before.sockets.tcp) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.tcpOptions handle minted : PublicAsk p).Returns before := by
  obtain ⟨answer, run, _⟩ := fit.options_returns p.storage.tcpEntries handle
  exact ⟨answer, run⟩

#print axioms PublicReached.addTcp_returns
#print axioms PublicAsk.tcpOptions_returns

end StackGlue.Poll
