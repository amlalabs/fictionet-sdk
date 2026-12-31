import DnsEngine.Effect.Lib.Climb
import DnsEngine.Effect.Responder.Resolve.Addresses
import DnsEngine.Effect.Responder.Resolve.LookedUp
import DnsEngine.Effect.Responder.Resolve.Target
import DnsEngine.Lemmas.Names.Anywhere
import DnsEngine.Lemmas.Responder.Lookup.Returns.ReplyRows
import DnsEngine.Lemmas.Responder.Lookup.Sets.TargetName

/-! # `looked_up` returns

It goes over earlier rows of the answer and authority sections, for the target of each. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsNameWire (usize_at)
open DnsEffect.Responder.Resolve (Addresses.At LookedUp LookedUp.At looked_up_effect Target target_effect mailKind octetAt)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- `target` returns for any octets. -/
private theorem target_returns (kind cls : U16) (x : Slice U8) {data : Usize} (room : data.val + 6 ≤ Usize.max) :
    ∃ found, responder.resolve.target kind cls x data = ok found := by
  suffices ∃ found, Target kind cls x data found from this.imp fun _ => (target_effect ..).mpr
  by_cases ns : kind = responder.store.NS
  · exact ⟨_, .ns ns⟩
  by_cases mail : mailKind kind
  · exact ⟨_, .mail ns mail⟩
  by_cases mx : kind = responder.store.MX
  · exact ⟨_, .mx ns mail mx (usize_at (data.val + 2) (by omega)).choose_spec⟩
  obtain ⟨t, isT⟩ := usize_at (data.val + 6) room
  by_cases srv : kind = responder.store.SRV ∧ cls = responder.resolve.IN ∧ octetAt x t.val ≠ 0
  · exact ⟨_, .srv ns mail mx srv.1 srv.2.1 isT srv.2.2⟩
  · exact ⟨_, .none ns mail mx isT srv⟩

/-- Every row of the answer and authority sections points at something or at nothing. -/
theorem row_at {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held phase s rp) {n stop : Usize} (lt : n.val < stop.val)
    (inReply : n.val < rp.answers.val + rp.authorities.val) : ∃ record x, Addresses.At MI s stop n record x := by
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨st, _, at_⟩ := id rows.built
  obtain ⟨record, x, read, flat⟩ := reply_row rows.built at_.stage_ref (n := n) (.inl inReply)
  obtain ⟨_, _, ready⟩ := inv.good.sizes.arenas
  have most := ready.stage_max
  have same := ready.stage_ref
  rw [at_.stage_ref, ok.injEq] at same
  rw [← same] at most
  have ends := flat.data_end
  have inside := flat.data_le
  simp only [List.length_take] at inside
  obtain ⟨found, target⟩ := target_returns record.kind record.class st (data := record.data.start) (by scalar_tac)
  cases found with
  | none => exact ⟨_, _, .none lt read at_.stage_ref target⟩
  | some found =>
    obtain ⟨_, labels, -⟩ := labels_returns (.staged flat.name_valid flat.name_at)
    obtain ⟨_, below⟩ := DnsEngineNames.below_returns (x := st) (by omega) found.1 labels
    exact ⟨_, _, .some lt read at_.stage_ref target fun _ => below⟩

/-- A target that a row points at is a valid name in the stage. -/
theorem target_staged {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held phase s rp) {n stop target : Usize} {record : fictionet_proto_dns.dns_message.Record} {six within : Bool}
    (at_ : Addresses.At MI s stop n record (some (target, six, within))) (inReply : n.val < rp.answers.val + rp.authorities.val) :
    ∃ host : Dns.Name, host.Valid ∧ DnsResponderLookupExact.StagedName MI s rp target host := by
  obtain ⟨_, rows⟩ := inv.rows
  cases at_ with
  | some _ read view points =>
    obtain ⟨_, _, read', flat⟩ := reply_row rows.built view (n := n) (.inl inReply)
    obtain rfl := DnsEffect.Lib.ok_inj (read'.symm.trans read)
    obtain ⟨host, -, valid, staged⟩ := DnsResponderLookupSets.target_name flat points
    exact ⟨host, valid, DnsResponderLookupReferral.stagedName_of MI view staged⟩

theorem looked_up_returns {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held phase s rp) (from_ : Usize) {stop : Usize} (inReply : stop.val ≤ rp.answers.val + rp.authorities.val)
    (pick : responder.resolve.Pick) (r : fictionet_proto_dns.dns_message.Record) (t : Usize) :
    ∃ seen, responder.resolve.Server.looked_up MI s from_ stop pick r t = ok seen := by
  have ⟨_, walk⟩ := DnsEffect.Lib.climb (n := stop.val) (motive := fun i => ∃ seen, LookedUp MI s stop pick r t i seen)
    (by scalar_tac) (fun _ past => ⟨_, .done past⟩)
    (fun i next lt succ ⟨_, rest⟩ => by
      obtain ⟨row, _, at_⟩ := row_at inv lt (by omega)
      obtain ⟨seen, here⟩ : ∃ seen, LookedUp.At MI s pick r t i seen := by
        by_cases same : row.kind = r.kind ∧ row.class = r.class
        · have wanted := at_.wanted pick
          generalize DnsEffect.Responder.Resolve.Addresses.wantedOf pick row.kind _ = found at wanted
          rcases found with _ | ⟨u, six⟩
          · exact ⟨_, .notTaken at_.read same wanted⟩
          · obtain ⟨_, _, ready⟩ := inv.good.sizes.arenas
            exact ⟨_, .target at_.read same wanted ready.stage_ref (DnsEngineNames.same_name_returns ..).choose_spec⟩
        · exact ⟨_, .other at_.read same⟩
      cases seen with
      | false => exact ⟨_, .next lt here succ rest⟩
      | true => exact ⟨_, .found lt ⟨rfl, here⟩⟩) from_
  exact ⟨_, (looked_up_effect ..).mpr walk⟩

end DnsResponderLookupReturns
