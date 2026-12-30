import DnsEngine.Effect.Names.Copied
import DnsEngine.Lemmas.Responder.Lookup
import DnsEngine.Lemmas.Responder.Lookup.Built.Follow
import DnsEngine.Lemmas.Responder.Undecoded

/-! # The zone lookup from its start

`lookup_start`: the state and the reply `answer` hands `Server::follow`, with
the question's name at the stage's front. `missing_named`: a name that
`follow` hands back as missing is valid. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderEchoed (echoReply)
open DnsResponderLookup (staged0)

namespace DnsResponderLookupDone

variable {M Z R B O S X : Type}

/-- Where the lookup starts: the store invariant, no record yet, and the
question's name staged at the front. -/
theorem lookup_start (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {t : S}
    {s1 : Slice U8} {len1 : Usize} {n : Dns.Name} (hv : n.Valid)
    (ht : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok s1) (hlen : len1.val = n.flat.length)
    (hl : ∀ st0, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st0 →
      s1.length = st0.length)
    (hat : Dns.Wire.At (wireOf (s1.val.take len1.val)) 0 n.flat) (opt : Bool)
    (asked : responder.read.Asked) (any : responder.write.AnyAnswer) :
    DnsResponderStore.StoreGood MI config (staged0 s t) ∧
      Built MI (staged0 s t) (echoReply opt responder.write.NOERROR len1 asked any) Secs.empty ∧
      NameIn MI (staged0 s t) (echoReply opt responder.write.NOERROR len1 asked any) 0#usize
        (echoReply opt responder.write.NOERROR len1 asked any).qname_len := by
  have hrd := DnsResponderUndecoded.store_ready MI config s hg
  obtain ⟨st0, hst0, hstl, hmax0⟩ := hrd.stage
  obtain ⟨rows, hrows⟩ := hrd.sections
  have hl1 := hl st0 hst0
  have hfl : n.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  exact ⟨DnsResponderStore.StoreGood.frame MI hg t s.arenas.sections s.scratch
      (fun x hx => by rw [hst0, ok.injEq] at hx; subst hx; exact ⟨s1, ht, hl1⟩) (fun rs h => ⟨rs, h, rfl⟩),
    built_empty MI _ _ s1 ht rows hrows (by simp only [echoReply, DnsBuild.reply]; omega)
      (hrd.rows_pos rows hrows) rfl rfl rfl rfl,
    ⟨n, hv, hlen, fun st h => by rw [ht, ok.injEq] at h; subst h; exact hat⟩⟩

/-- What `Name::copied` takes out of the stage is the name that lies there. -/
theorem copied_isName {st : Slice U8} {a l : Usize} {k : Nat} {n : Dns.Name} {nm : names.Name} (valid : n.Valid) (length : l.val = n.flat.length)
    (staged : Dns.Wire.At (wireOf (st.val.take k)) a.val n.flat) (copied : names.Name.copied st a l = ok nm) : IsName nm n := by
  obtain ⟨post, hpost⟩ := at_prefix (List.take_prefix _ _) staged
  have hlen255 : n.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact valid.2
  have hin : a.val + l.val ≤ st.length := by
    have := congrArg List.length hpost
    simp only [wireOf, List.length_drop, List.length_map, List.length_append] at *
    have : 1 ≤ n.flat.length := by simp [Dns.Name.flat]
    simp only [Slice.length]; omega
  obtain ⟨nm', hrun, hbytes⟩ := DnsEffect.Names.copied_eq st a l hin (by omega)
  rw [copied, ok.injEq] at hrun; subst hrun
  exact ⟨valid, by rw [hbytes, DnsResponderLift.wireOf_take, DnsResponderLift.wireOf_drop, hpost, length, List.take_left]⟩

theorem missing_named (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    DnsResponderLookup.MissingNamed MI (DnsResponderStore.StoreGood MI) := by
  intro config s ask t len1 s1 n opt asked any self1 rp1 a l st nm hg hv ht hlen hl hat hfol hst hcp
  obtain ⟨hg0, hb0, hn0⟩ := lookup_start MI hg hv ht hlen hl hat opt asked any
  obtain ⟨m, hmv, hml, hmat⟩ := (follow_inv MI hlaw hg0 _ ask hb0 hn0 hfol).missing a l rfl
  exact ⟨m, copied_isName hmv hml (hmat st hst) hcp⟩

end DnsResponderLookupDone
