import CoreProofs.Lemmas.CountedLength
import Library
import UdpLayer.Lemmas.Rfc.ReceiveQueue
import UdpLayer.Top.Form.SameMemory

/-! # No call of a queue changes the size of its memory

Every call of `Queue` that changes a queue gives one of the same sizes (`SameSizes`), whatever the queue holds
(`pop_sizes`, `push_sizes`, ...). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerRfc (Lawful)

set_option autoImplicit false

namespace UdpQueue

variable {α β X T M P AD : Type}

/-- `post` holds of what `run` answers, if it answers. -/
def Gives (run : Result α) (post : α → Prop) : Prop := ∀ a, run = ok a → post a

private theorem gives_ok {a : α} {post : α → Prop} : Gives (ok a) post ↔ post a :=
  ⟨fun h => h a rfl, fun h _ is => Library.ok_inj is ▸ h⟩

private theorem gives_bind {run : Result α} {next : α → Result β} {post : β → Prop} :
    Gives (run >>= next) post ↔ Gives run fun a => Gives (next a) post :=
  ⟨fun h a ran b rest => h b (by rw [ran]; exact (bind_ok a next).trans rest),
    fun h b ran => have ⟨a, first, rest⟩ := Library.bind_ok_inv ran; h a first b rest⟩

private theorem Gives.mono {run : Result α} {post post' : α → Prop} (h : Gives run post) (weaker : ∀ a, post a → post' a) :
    Gives run post' := fun a ran => weaker a (h a ran)

private theorem gives_any {run : Result α} {post : α → Prop} (h : ∀ a, post a) : Gives run post := fun a _ => h a

variable {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

/-! ## The calls of slices -/

/-- Storage written back at its length. -/
theorem gives_as_mut {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (lawful : Lawful r m) (x : X) :
    Gives (m.as_mut x) fun got => ∀ s : Slice T, s.length = got.1.length → SameLength r x (got.2 s) := by
  refine fun ⟨s, back⟩ ran s' same_ => ⟨fun {was} read => ?_⟩
  obtain ⟨_, _, at_⟩ := lawful x
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (at_.as_mut.symm.trans ran)
  obtain rfl := Library.ok_inj (at_.as_ref.symm.trans read)
  exact ⟨s', at_.write_back s' same_, same_⟩

private theorem gives_index_mut (s : Slice T) (i : Usize) :
    Gives (s.index_mut_usize i) fun got => ∀ x, (got.2 x).length = s.length :=
  gives_bind.2 <| gives_any fun _ => gives_ok.2 fun _ => by simp

private theorem gives_update (s : Slice T) (i : Usize) (x : T) :
    Gives (s.update i x) fun s' => s'.length = s.length := by
  unfold Slice.update
  split
  · exact fun _ ran => by simp at ran
  · exact gives_ok.2 (by simp [Slice.length])

private theorem gives_range (s : Slice T) (range : core.ops.range.Range Usize) :
    Gives (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s range)
      fun got => ∀ part, (got.2 part).length = s.length := by
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  split
  · exact gives_ok.2 (by simp [Slice.length])
  · exact fun _ ran => by simp at ran

private theorem gives_split (s : Slice T) (at_ : Usize) :
    Gives (core.slice.Slice.split_at_mut s at_) fun got => ∀ parts, (got.2 parts).length = s.length := by
  unfold core.slice.Slice.split_at_mut
  split
  · refine gives_ok.2 fun parts => ?_
    dsimp only
    split
    · next same_ => simp_all [Slice.length]
    · rfl
  · exact fun _ ran => by simp at ran

private theorem gives_add (x y : Usize) : Gives (x + y) fun z => z.val = x.val + y.val :=
  fun _ ran => Counted.uscalar_add_ok ran

private theorem gives_sub (x y : Usize) : Gives (x - y) fun z => x.val = z.val + y.val :=
  fun _ ran => Counted.uscalar_sub_ok ran

/-- A loop that gives what its rest gives, from the next place on. -/
private theorem gives_loop {S I : Type} {loop : S → I → Result S} {E : S → S → Prop} (left : I → Nat)
    (step : ∀ s i, (∀ s' i', left i' < left i → Gives (loop s' i') (E s')) → Gives (loop s i) (E s)) (s : S) (i : I) :
    Gives (loop s i) (E s) := by
  induction measured : left i using Nat.strongRecOn generalizing s i with
  | ind _ ih => exact step s i fun s' i' less => ih _ (measured ▸ less) s' i' rfl

/-- One statement of a call after the other, with what is `known` of the calls it makes. At the end the storage is as it
was, or written back at its length by this call or by those. -/
local syntax "each_statement" "[" term,* "]" : tactic
local macro_rules
  | `(tactic| each_statement [$known,*]) => `(tactic| (repeat' first
    $[| (refine Gives.mono $known ?_ <;> intros)]*
    | (refine (gives_index_mut _ _).mono ?_; intros)
    | (refine (gives_range _ _).mono ?_; intros)
    | (refine (gives_split _ _).mono ?_; intros)
    | (refine (gives_update _ _ _).mono ?_; intros)
    | (refine (gives_add _ _).mono ?_; intros)
    | (refine (gives_sub _ _).mono ?_; intros)
    | refine gives_ok.2 ?_
    | refine gives_bind.2 ?_
    | dsimp only [uncurry]
    | split
    | (refine gives_any ?_; intros)) <;> first
    | exact .refl _
    | assumption
    | (apply Nat.lt_of_succ_le; grind)
    | grind only [SameSizes, SameLength.refl, SameLength.trans, SameSizes.trans])

theorem put_sizes (payloads : Lawful refP mutP) {q : Queue M P} {at_ : Usize} {part : Slice U8} :
    Gives (Queue.put refM mutM refP mutP q at_ part) fun got => SameSizes refM refP q got.2 := by
  unfold Queue.put
  each_statement [gives_as_mut payloads _]

/-! ## The loops -/

theorem fail_v6_loop_sizes (metas : Lawful refM mutM) (t : M) (start len : Usize) (hop : U128)
    (entries seen : Usize) : Gives (Queue.fail_v6_loop refM mutM t start len hop entries seen) (SameLength refM t) := by
  refine gives_loop (loop := fun t seen => Queue.fail_v6_loop refM mutM t start len hop entries seen)
    (len.val - ·.val) (fun t seen ih => ?_) t seen
  unfold Queue.fail_v6_loop
  each_statement [gives_as_mut metas _, ih _ _ ?_]

theorem rebase_loop_sizes (metas : Lawful refM mutM) (t : M) (start len from_ to_ entries seen : Usize) :
    Gives (Queue.rebase_loop refM mutM t start len from_ to_ entries seen) (SameLength refM t) := by
  refine gives_loop (loop := fun t seen => Queue.rebase_loop refM mutM t start len from_ to_ entries seen)
    (len.val - ·.val) (fun t seen ih => ?_) t seen
  unfold Queue.rebase_loop
  each_statement [gives_as_mut metas _, ih _ _ ?_]

theorem revoke_unspecified_loop_sizes (metas : Lawful refM mutM) (t : M) (start len : Usize) (port : U16)
    (entries seen : Usize) :
    Gives (Queue.revoke_unspecified_loop refM mutM t start len port entries seen) (SameLength refM t) := by
  refine gives_loop (loop := fun t seen => Queue.revoke_unspecified_loop refM mutM t start len port entries seen)
    (len.val - ·.val) (fun t seen ih => ?_) t seen
  unfold Queue.revoke_unspecified_loop
  each_statement [gives_as_mut metas _, ih _ _ ?_]

theorem check_sources_loop_sizes (metas : Lawful refM mutM) (lists : memory.AddressList AD) (t : M)
    (start len : Usize) (s4 : U32) (s6 : U128) (addresses : AD) (entries seen : Usize) :
    Gives (Queue.check_sources_loop refM mutM lists t start len s4 s6 addresses entries seen) (SameLength refM t) := by
  refine gives_loop
    (loop := fun t seen => Queue.check_sources_loop refM mutM lists t start len s4 s6 addresses entries seen)
    (len.val - ·.val) (fun t seen ih => ?_) t seen
  unfold Queue.check_sources_loop
  each_statement [gives_as_mut metas _, ih _ _ ?_]

theorem move_entries_loop_sizes (metas : Lawful refM mutM) (t : M) (start gap entries to_ : Usize) :
    Gives (Queue.move_entries_loop refM mutM t start gap entries to_) (SameLength refM t) := by
  refine gives_loop (loop := fun t to_ => Queue.move_entries_loop refM mutM t start gap entries to_)
    (·.val) (fun t to_ ih => ?_) t to_
  unfold Queue.move_entries_loop
  each_statement [gives_as_mut metas _, ih _ _ ?_]

theorem move_down_loop_sizes (payloads : Lawful refP mutP) (q : Queue M P) (end_ gap from_ : Usize)
    (some_ : gap ≠ 0#usize) :
    Gives (Queue.move_down_loop mutP q end_ gap from_) (SameSizes refM refP q) := by
  refine gives_loop (loop := fun q from_ => Queue.move_down_loop mutP q end_ gap from_)
    (end_.val - ·.val) (fun q from_ ih => ?_) q from_
  unfold Queue.move_down_loop
  each_statement [gives_as_mut payloads _, ih _ _ ?_]

theorem move_up_loop_sizes (payloads : Lawful refP mutP) (q : Queue M P) (from_ gap end_ : Usize)
    (some_ : gap ≠ 0#usize) :
    Gives (Queue.move_up_loop mutP q from_ gap end_) (SameSizes refM refP q) := by
  refine gives_loop (loop := fun q end_ => Queue.move_up_loop mutP q from_ gap end_)
    (·.val) (fun q end_ ih => ?_) q end_
  unfold Queue.move_up_loop
  each_statement [gives_as_mut payloads _, ih _ _ ?_]

/-! ## The calls -/

theorem move_entries_sizes (metas : Lawful refM mutM) {q : Queue M P} {count gap : Usize} :
    Gives (Queue.move_entries refM mutM refP mutP q count gap) (SameSizes refM refP q) := by
  unfold Queue.move_entries
  each_statement [move_entries_loop_sizes metas _ _ _ _ _]

theorem rebase_sizes (metas : Lawful refM mutM) {q : Queue M P} {first from_ to_ : Usize} :
    Gives (Queue.rebase refM mutM refP mutP q first from_ to_) (SameSizes refM refP q) := by
  unfold Queue.rebase
  each_statement [rebase_loop_sizes metas _ _ _ _ _ _ _]

theorem wrap_runs_sizes (metas : Lawful refM mutM) (payloads : Lawful refP mutP) {q : Queue M P} :
    Gives (Queue.wrap_runs refM mutM refP mutP q) (SameSizes refM refP q) := by
  unfold Queue.wrap_runs
  each_statement [move_up_loop_sizes (refM := refM) payloads _ _ _ _ ?_, rebase_sizes metas]

theorem reserve_sizes (metas : Lawful refM mutM) (payloads : Lawful refP mutP) {q : Queue M P}
    {here there : fictionet_core.addresses.Address} {port : U16} {entry : Entry} {len : Usize} :
    Gives (Queue.reserve refM mutM refP mutP q here there port entry len) fun got => SameSizes refM refP q got.2 := by
  unfold Queue.reserve
  each_statement [gives_as_mut metas _, wrap_runs_sizes metas payloads]

theorem push_sizes (metas : Lawful refM mutM) (payloads : Lawful refP mutP) {q : Queue M P}
    {here there : fictionet_core.addresses.Address} {port : U16} {entry : Entry} {options data : Slice U8} :
    Gives (Queue.push refM mutM refP mutP q here there port entry options data)
      fun got => SameSizes refM refP q got.2 := by
  unfold Queue.push
  each_statement [reserve_sizes metas payloads, put_sizes payloads]

theorem push_parts_sizes (metas : Lawful refM mutM) (payloads : Lawful refP mutP) {q : Queue M P}
    {m : Meta} {first second : Slice U8} :
    Gives (Queue.push_parts refM mutM refP mutP q m first second) fun got => SameSizes refM refP q got.2 := by
  unfold Queue.push_parts
  each_statement [gives_as_mut metas _, wrap_runs_sizes metas payloads, put_sizes payloads]

theorem close_run_sizes (metas : Lawful refM mutM) (payloads : Lawful refP mutP) {q : Queue M P}
    {before : Usize} :
    Gives (Queue.close_run refM mutM refP mutP q before) (SameSizes refM refP q) := by
  unfold Queue.close_run
  each_statement [move_up_loop_sizes (refM := refM) payloads _ _ _ _ ?_, move_down_loop_sizes (refM := refM) payloads _ _ _ _ ?_, rebase_sizes metas, move_entries_sizes metas]

theorem pop_front_sizes {q : Queue M P} :
    Gives (Queue.pop_front refM mutM refP mutP q) (SameSizes refM refP q) := by
  unfold Queue.pop_front
  each_statement []

theorem pop_sizes {q : Queue M P} :
    Gives (Queue.pop refM mutM refP mutP q) (SameSizes refM refP q) := by
  unfold Queue.pop
  each_statement [pop_front_sizes]

theorem remove_sizes (metas : Lawful refM mutM) (payloads : Lawful refP mutP) {q : Queue M P}
    {before : Usize} :
    Gives (Queue.remove refM mutM refP mutP q before) (SameSizes refM refP q) := by
  unfold Queue.remove
  each_statement [close_run_sizes metas payloads, pop_front_sizes]

theorem set_wait_sizes (metas : Lawful refM mutM) {q : Queue M P} {before : Usize} {wait : WaitV6} :
    Gives (Queue.set_wait refM mutM refP mutP q before wait) (SameSizes refM refP q) := by
  unfold Queue.set_wait
  each_statement [gives_as_mut metas _]

theorem fail_v6_sizes (metas : Lawful refM mutM) {q : Queue M P} {hop : U128} :
    Gives (Queue.fail_v6 refM mutM refP mutP q hop) (SameSizes refM refP q) := by
  unfold Queue.fail_v6
  each_statement [fail_v6_loop_sizes metas _ _ _ _ _ _]

theorem revoke_unspecified_sizes (metas : Lawful refM mutM) {q : Queue M P} {port : U16} :
    Gives (Queue.revoke_unspecified refM mutM refP mutP q port) (SameSizes refM refP q) := by
  unfold Queue.revoke_unspecified
  each_statement [revoke_unspecified_loop_sizes metas _ _ _ _ _ _]

theorem check_sources_sizes (metas : Lawful refM mutM) {q : Queue M P}
    {lists : memory.AddressList AD} {s4 : U32} {s6 : U128} {addresses : AD} :
    Gives (Queue.check_sources refM mutM refP mutP lists q s4 s6 addresses) (SameSizes refM refP q) := by
  unfold Queue.check_sources
  each_statement [check_sources_loop_sizes metas _ _ _ _ _ _ _ _ _]

end UdpQueue
