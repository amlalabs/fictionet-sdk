module

public import DomainNamesProofs.Effect.Sni
public import DomainNamesProofs.Lemmas.Syntax
public import DomainNamesProofs.Lemmas.SniFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names
open DomainNamesProofs.Effect

namespace DomainNameSni

set_option backward.isDefEq.respectTransparency false

local notation "serverInst" => fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView

def serverView (n : fictionet_proto_domain_names.ServerName) : DomainNames.ServerName :=
  ⟨n.name_type, n.payload.val⟩

def serverNamesView (ns : Slice fictionet_proto_domain_names.ServerName) : List DomainNames.ServerName :=
  ns.val.map serverView

theorem sniEntryValid_eq (kind : U8) (payload : List U8) :
    sniEntryValid kind payload = DomainNameSniFacts.payloadValid ⟨kind, payload⟩ := by
  simp only [sniEntryValid, DomainNameSniFacts.payloadValid, DomainNameSyntax.isSniHostName_eq]

theorem sniTailLoop_eq (seen : U8 → Bool) (total : Nat) (ht : total ≤ 65535)
    (ns : List DomainNames.ServerName) :
    sniTailLoop seen total (ns.map (fun n => (n.nameType, n.payload))) =
      decide (DomainNameSniFacts.tailValid seen total ns) := by
  induction ns generalizing seen total with
  | nil =>
    simp [sniTailLoop, DomainNameSniFacts.tailValid, DomainNameSniFacts.size, ht]
  | cons n rest ih =>
    simp only [List.map_cons, sniTailLoop, DomainNameSniFacts.tail_decision, sniEntryValid_eq]
    by_cases hs : seen n.nameType = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : total > 65532
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        by_cases hl : n.payload.length > 65532 - total
        · simp [hl]
        · simp only [hl, ↓reduceIte]
          by_cases hp : DomainNameSniFacts.payloadValid n = true
          · simp only [hp, ↓reduceIte]
            exact ih (markKind seen n.nameType) (total + (3 + n.payload.length)) (by omega)
          · simp [hp]

theorem sni_payload_valid_spec (kind : U8) (payload : Slice U8) :
    fictionet_proto_domain_names.sni_payload_valid kind payload =
      ok (DomainNameSniFacts.payloadValid ⟨kind, payload.val⟩) := by
  rw [sni_payload_valid_effect, sniEntryValid_eq]

theorem sni_list_valid_spec (names : Slice fictionet_proto_domain_names.ServerName) :
    fictionet_proto_domain_names.sni_list_valid serverInst names =
      ok (DomainNames.sniListValid (serverNamesView names)) := by
  rw [sni_list_valid_effect, DomainNameSniFacts.list_valid]
  have hmap : serverPairs names = (serverNamesView names).map (fun n => (n.nameType, n.payload)) := by
    simp [serverPairs, serverNamesView, serverView, List.map_map, Function.comp_def]
  simp only [sniListEval, hmap, List.isEmpty_map]
  rw [sniTailLoop_eq (fun _ => false) 0 (by omega)]

#print axioms sni_list_valid_spec

end DomainNameSni
