import Charter.FirstSurface
namespace Charter.Signing
open Legislation Charter

/-- A receipt recorded at a minute, for certificates built from real records. -/
def receipt (minute : Nat) (q : Q) (value : (Q.ty q).Value) (doc : String) : Entry Q Unit :=
  attest none q ⟨rfl, value, doc, ⟨minute⟩, ⟨minute⟩, none, ()⟩

def viewAt (minute : Nat) : View Unit := ⟨(), ⟨minute⟩, ⟨minute⟩⟩

end Charter.Signing
