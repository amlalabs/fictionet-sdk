import TcpLayer.Top.Calls.AnswerLog
import TcpLayer.Top.Calls.AnsweredOnly
import TcpLayer.Top.Calls.LeftEntry
import TcpLayer.Top.Calls.LeftRow
import TcpLayer.Top.Calls.SynNoReset
import TcpLayer.Top.Calls.WaitDated

/-! # A dial that heard only the answer to its SYN, through a run of the host

`AnsweredOnly` stays when a run brings the connection nothing and the user at most sends (`AnsweredOnly.still`), and through
a run without calls that brought no more than the answer (`AnsweredOnly.quiet`). `AnsweredOnly.since`: when the connection is
over after such a run and its SYN went before the run, a segment that went before the run is three minutes old. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle} {nm : TcpName}

local notation "record" log:max => subLog (tcpNameId nm) (toHostLog (project log))

theorem AnsweredOnly.still (alone : AnsweredOnly (record l))
    (rel : TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) h)
    (named : tcpNameId nm ∈ names (toHostLog (project l))) (sends : OnlySends (record es))
    (unheard : ∀ x ∈ record es, ¬ Heard x.ev) : AnsweredOnly (record (l ++ es)) := by
  have joined : record (l ++ es) = record l ++ record es := by
    rw [project_append, subLog_hostLog_append]
  have answers : AnswersHeard (record (l ++ es)) := fun x there heard => by
    rw [joined] at there
    exact (List.mem_append.mp there).elim (alone.answers x · heard) fun new => (unheard x new heard).elim
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, reads, -, -⟩ := base.witness
  have shaped := answers.shaped reads (by
    rw [project_append, toHostLog_append]
    exact (Uniq.names_append ..) ▸ List.mem_append_left _ named)
  rw [joined] at answers shaped ⊢
  refine alone.append sends answers fun a => ?_
  have quiet : rxs (protoOf (record es)) = [] :=
    Shaped.unheard (fun x there => shaped x (List.mem_append_right _ there)) unheard
  rw [protoOf, List.map_append, Uniq.entries_append, SendStream.proj_append]
  exact (reads_still quiet).2.2.trans (alone.finless a)

theorem AnsweredOnly.quiet (alone : AnsweredOnly (record l)) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (uncalled : ∀ call, .above (.call (.inl call)) ∉ xs)
    (heard : AnswersHeard (record (l ++ es)) ∧ Finless (record (l ++ es))) : AnsweredOnly (record (l ++ es)) := by
  simp only [project_append, subLog_hostLog_append] at heard ⊢
  exact alone.append (by rw [OnlySends, no_given_entry rel rel' uncalled]; nofun) heard.1 heard.2

theorem AnsweredOnly.since (alone : AnsweredOnly (record (l ++ es)))
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (uncalled : ∀ call, .above (.call (.inl call)) ∉ xs) (stays : ∀ x ∈ record l, ¬ UserLeft x.ev)
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} (first : x ∈ record l) {tx : Tx} {more : SendMore}
    (is : x.ev = .entry (.sent tx more)) (syn : tx.seg.header.flags.syn = true) (closed : NameClosed mem s' nm) :
    ∃ y ∈ record l, ∃ e, y.ev = .entry e ∧ StartsWait e ∧ e.time + 180001 ≤ s'.clock.val := by
  have named : tcpNameId nm ∈ names (toHostLog (project (l ++ es))) := by
    rw [project_append, toHostLog_append]
    exact (Uniq.names_append ..) ▸ List.mem_append_left _ (mem_names_of_conn_mem (Uniq.mem_subLog first))
  obtain ⟨y, inside, f, read, went, late⟩ := alone.waited rel' named (fun z there left => by
    obtain ⟨t, user, is, leaves⟩ := rel'.asked_of_userLeft (Uniq.mem_subLog there) left
    rw [project_append, subLog_hostLog_append] at there
    rcases List.mem_append.mp there with old | new
    · exact stays z old left
    · obtain ⟨_, _, _, _, crossed, -⟩ := left_entry rel rel' (Uniq.mem_subLog new) is leaves
      exact uncalled _ crossed) closed
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨_, reads, -, -⟩ := base.witness
  obtain ⟨z, old, e, is, starts, order⟩ := wait_since rel' first is (syn_no_reset reads first is syn) inside read went
  exact ⟨z, old, e, is, starts, by omega⟩

end TcpTop
