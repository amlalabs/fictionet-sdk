import TcpLayer.Lemmas.Data.Recv.ReadableSpec
import TcpLayer.Lemmas.ReceiveGives.Answer
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Answers.Receive
import TcpLayer.Top.Calls.ReceiveGives
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # What a RECEIVE is answered, and what the rules allow it to be answered

The answer "received" of a RECEIVE on a name, in any log and history the rules allow after those of the host
(`Kept`), against what the name's row has unread:

* `received_is_event`: it is the one RECEIVE event of the name in the log, with the octets of the answer.
* `received_adds`: so those octets are all that the log says RECEIVE gave on the name (`receivedOn`).
* `received_gives_unread`: its octets are the first ones unread. So with none unread no RECEIVE gives any.
* `receive_takes_unread`: a RECEIVE for a count that is unread is answered with exactly that many, in every state of
  the row, and the rules allow the answer.

RFC 9293 3.10.3: "Reassemble queued incoming segments into receive buffer and return to user." -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerReceiveGives
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn} {count n : Usize} {data : Slice U8} {out : List U8}

/-- The octets RECEIVE gave on the name in a log. -/
def receivedOn (l : List TcpSettleEv) (nm : TcpName) : Bytes :=
  receivedStream (entries ((subLog (tcpNameId nm) (toHostLog (project l))).map Tagged.ev))

theorem receivedOn_append : receivedOn (l ++ es) nm = receivedOn l nm ++ receivedOn es nm := by
  unfold receivedOn
  rw [project_append, toHostLog_append, Uniq.subLog_append, List.map_append, entries_append, SendStream.receivedStream_append]

theorem received_is_event (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (after : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ es)
      (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))), .up (.answer (.inl (.Received n, out)))])) :
    ∃ between x later t, subLog (tcpNameId nm) (toHostLog (project es)) = between ++ x :: later ∧
      Quiet (between.map Tagged.ev) ∧ x.ev = .entry (.user t (.receive (tcpOcts (out.take n.val)))) ∧
      ∀ y ∈ later, ∀ t' d, y.ev ≠ .entry (.user t' (.receive d)) := by
  obtain ⟨below, above, up, -⟩ := before.step after
  obtain ⟨⟨⟨⟨ds, reads, -⟩, -⟩, -⟩, -⟩ := after.allowed
  rw [project_append, toHostLog_append] at reads
  obtain ⟨u, told, one⟩ : ∃ u, tcpReadingWithSettle.up (.answer (.inl (.Received n, out))) u ∧
      es.flatMap (tcpForm config key cookieKey deviceMtu).up = [u] := by
    generalize es.flatMap (tcpForm config key cookieKey deviceMtu).up = ups at up
    cases up with
    | cons told rest => cases rest; exact ⟨_, told, rfl⟩
  cases u with
  | base u =>
    obtain ⟨who, rfl⟩ := told
    exact received_event reads below above one
  | _ => cases told

/-- The octets RECEIVE gave on the name since are those of the answer. -/
theorem received_adds (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (after : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ es)
      (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))), .up (.answer (.inl (.Received n, out)))])) :
    receivedOn es nm = tcpOcts (out.take n.val) := by
  unfold receivedOn
  obtain ⟨between, x, later, t, next, quiet, receive, none_⟩ := received_is_event before after
  obtain ⟨⟨⟨⟨_, reads, -⟩, -⟩, -⟩, -⟩ := after.allowed
  rw [project_append, toHostLog_append] at reads
  have member : x ∈ subLog (tcpNameId nm) (toHostLog (project es)) := by rw [next]; simp
  have record := reads.1 _ (mem_names_of_conn_mem
    (List.mem_append_right (toHostLog (project l)) (Uniq.mem_subLog member)))
  have inside {ys : List (Tagged Msg)} (part : ys ⊆ subLog (tcpNameId nm) (toHostLog (project es))) :
      ∀ e ∈ ys.map Tagged.ev,
        e ∈ (subLog (tcpNameId nm) (toHostLog (project l) ++ toHostLog (project es))).map Tagged.ev := by
    rw [Uniq.subLog_append]
    exact List.map_subset _ (List.subset_append_of_subset_right _ part)
  have first := (quiet.reads record (inside (by rw [next]; simp))).2
  have last := none_given record (inside (ys := later) (by rw [next]; simp)) fun t' d listed => by
    obtain ⟨y, here, is⟩ := List.mem_map.mp listed
    exact none_ y here t' d is
  rw [next, List.map_append, List.map_cons, receive, entries_append, SendStream.receivedStream_append, first, List.nil_append]
  change tcpOcts (out.take n.val) ++ receivedStream (entries (later.map Tagged.ev)) = _
  rw [last, List.append_nil]

theorem tcpOcts_injective {a b : List U8} (same : tcpOcts a <+: tcpOcts b) : a <+: b := by
  rw [List.prefix_iff_eq_take] at same ⊢
  unfold tcpOcts at same
  rw [← List.map_take, List.length_map] at same
  refine List.map_injective_iff.mpr (fun x y is => UScalar.eq_of_val_eq ?_) same
  have values := congrArg UInt8.toNat is
  have low (z : U8) : z.val < 256 := z.hBounds
  rwa [UInt8.toNat_ofNat_of_lt' (low x), UInt8.toNat_ofNat_of_lt' (low y)] at values

/-- What the rules allow a RECEIVE on the name of a row to be answered with next: the first octets unread. -/
theorem received_gives_unread (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation)
    (after : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ es)
      (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))), .up (.answer (.inl (.Received n, out)))])) :
    out.take n.val <+: TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer := by
  obtain ⟨between, x, later, t, next, quiet, receive, -⟩ := received_is_event rel.1 after
  obtain ⟨⟨⟨⟨ds, reads, -⟩, -⟩, -⟩, -⟩ := after.allowed
  rw [project_append, toHostLog_append] at reads
  exact tcpOcts_injective (receive_gives_unread rel read owned next quiet receive reads)

/-- A RECEIVE for `count` octets, no more than are unread, is answered with the first `count` of them. -/
theorem receive_takes_unread (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation)
    (some_ : 0 < count.val) (unread : count.val ≤ row.recv_buffer.len.val) (now : U64) (data : Slice U8) :
    ∃ out s' es, inPlaceCall mem s now (.ReceiveRead nm count, data) = ok ((.Received count, out), s') ∧
      out.take count.val = (TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer).take count.val ∧
      (out.take count.val).length = count.val ∧
      TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
        (h ++ [.above (.call (.inl (.ReceiveRead nm count, data))), .up (.answer (.inl (.Received count, out)))]) := by
  have before := rel
  obtain ⟨-, _, base, -, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have ring {row' : conn.Conn Bf Rn}
      (is : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row')) :
      RingWf (bufLaw laws) row'.recv_buffer := by
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans is))
    exact (rows.rows.slot_wf nm.row row slot).recv_wf
  obtain ⟨x, s', es, ran, after, -⟩ :=
    (tcp_meets_open_resolution_with_settle (memoryOf := fun _ => none) (laws := laws)).call now (.inl (.ReceiveRead nm count, data)) trivial before
  obtain ⟨⟨⟨answer, out⟩, s₁⟩, call, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  have host := TcpLayerAnswers.in_place_call call
  obtain ⟨-, answered⟩ := TcpLayerAnswers.receive_answer rows.rows (t := TcpLayerStepClock.stepped s now)
    (by rw [TcpLayerStepClock.stepped_eq]) slot host
  obtain ⟨n, rfl, size⟩ := (answered owned).2 (by
    unfold TcpEffect.receiveRefusal
    exact ite_eq_left (show 0 < row.recv_buffer.len.val by omega))
  obtain rfl : n = count := UScalar.eq_of_val_eq (by omega)
  obtain ⟨a, b, readable, -, holds⟩ := TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ is _ => ring is
  have octets : out = TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer := by
    dsimp only [inPlaceCall] at call
    obtain ⟨⟨a', b'⟩, front, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (front.symm.trans readable)
    rw [uncurry_apply_pair] at call
    obtain ⟨⟨_, _⟩, -, call⟩ := Library.bind_ok_inv call
    rw [uncurry_apply_pair] at call
    obtain ⟨is, -⟩ := Library.ok_pair_inj call
    exact (congrArg Prod.snd is).symm.trans ((holds row read).1 owned)
  refine ⟨out, _, es, call, by rw [octets], ?_, after⟩
  rw [octets, List.length_take, TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row.recv_buffer (ring read)]
  omega

end TcpTop
