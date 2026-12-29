import TcpLayer.Top.Calls.AnswerNow
import TcpLayer.Top.Calls.DialHeard

/-! # What the record of a dial heard while its row holds the answer alone

`NameAnswered.heard`: the row of an active OPEN is not over and took the `<SYN,ACK>` to its SYN, and at most one thing came
for it. Then all that its record heard is that answer (`AnswersHeard`), and the connection took no FIN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {pair : Lookup.Pair Address}
  {seq room irs edge window : Nat}

theorem NameAnswered.heard (answered : NameAnswered mem s nm irs edge window)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (on : DialOn mem s l nm pair 1 seq room)
    (open_ : ¬ NameClosed mem s nm) :
    let record := subLog (tcpNameId nm) (toHostLog (project l))
    AnswersHeard record ∧ Finless record := by
  obtain ⟨row, slot, same, live⟩ : ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧
      row.incarnation.state ≠ .Closed := by simpa [NameClosed] using open_
  have was := (answered row slot same).resolve_left fun spent => live spent.1
  obtain ⟨_, _, _, _, opened⟩ := on.opened
  have one := on.ran rel
  have shaped : Shaped (subLog (tcpNameId nm) (toHostLog (project l))) := dial_shaped rel opened
  obtain ⟨_, c, _, dialled, -⟩ := dialledRow_of_open rel opened (.of_one one) slot same live
  obtain ⟨x, _, answer, -, -, answers⟩ := was.log dialled one
  obtain ⟨before, y, later, split, unheard, quiet, -, -, -, processed, syn, -⟩ := answers.split
  obtain ⟨before', later', split', unheard', quiet', -⟩ := answer.split
  obtain rfl : x = y := by
    have := congrArg rxs (split'.symm.trans split)
    simpa [rxs_received, unheard, quiet, unheard', quiet'] using this
  -- The entry of that segment is all that the record heard.
  obtain ⟨m, w, there, is⟩ := shaped.received (show .received x ∈ ranIn _ _ by rw [split]; simp)
  refine ⟨fun z member heard => ?_, fun a => (answer.reads a).2.2⟩
  obtain ⟨n, at_⟩ := List.mem_iff_getElem?.mp there
  have first := first_of_few on.heard at_ (is ▸ trivial)
  obtain rfl : z = w := by
    obtain ⟨k, here⟩ := List.mem_iff_getElem?.mp member
    rcases lt_trichotomy k n with less | rfl | more
    · exact (first z (List.mem_of_getElem? (List.getElem?_take_of_lt less ▸ here)) heard).elim
    · exact Option.some.inj (here.symm.trans at_)
    · exact (first_of_few on.heard here heard w (List.mem_of_getElem? (List.getElem?_take_of_lt more ▸ at_))
        (is ▸ trivial)).elim
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, own, rows, -⟩ := base.witness
  exact ⟨x, m, is, syn, processed, first_active own (base.opened.first _)
    (rows.rows.listen_start_clean _ on.named) (mem_subLog_of_entry opened) (fun w inside => (shaped w inside).1) at_ is
    (fun w inside _ _ came => first w inside (came ▸ trivial)) syn processed⟩

end TcpTop
