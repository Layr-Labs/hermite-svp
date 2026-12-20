import RiscvMachine

namespace HermiteSVP.Mid2S

open Riscv RiscvZkvm.Rv64

def code0 : List (BitVec 32) := [
  0x00853403, 0x40d60663, 0x01053483, 0x01853903, 0x02053983, 0x02840333, 0x032903b3, 0x00730a33,
  0x02948333, 0x033983b3, 0x00730ab3, 0x02940333, 0x033903b3, 0x00730333, 0x02091913, 0x01240433,
  0x02099993, 0x013484b3, 0x00035663, 0x40600333, 0x409004b3, 0x1d4ae063, 0x00131313, 0x001a1e13,
  0x41c303b3, 0x007a4e63, 0x01438eb3, 0x41da8ab3, 0x374af063, 0x408484b3, 0x04704263, 0x3740006f,
  0x41c383b3, 0x0343d063, 0x00730eb3, 0x41da8ab3, 0x354af063, 0x00141e93, 0x0003ce63, 0x41d484b3,
  0x01c0006f, 0x001e1e13, 0x41438eb3, 0x1f4ece63, 0x21c0006f, 0x407003b3, 0x409e84b3, 0x002a9e13,
  0x41c38333, 0x03535063, 0x00638eb3, 0x41da0a33, 0x335a7063, 0x00149e93, 0x41d40433, 0x18604e63,
  0x2f00006f, 0x41530eb3, 0x035ed463, 0x01d30e33
]
lemma len_code0 : code0.length = 60 := rfl

def code1 : List (BitVec 32) := [
  0x41da8333, 0x007e0e33, 0x41ca0a33, 0x00149e93, 0x009e8eb3, 0x408e8433, 0x175a6863, 0x2e40006f,
  0x415e8f33, 0x035f5463, 0x01d30e33, 0x007e0e33, 0x41ca0a33, 0x00149e93, 0x009e8eb3, 0x41d40433,
  0x000f0313, 0x155a6263, 0x2b80006f, 0x001e1f93, 0x09f35a63, 0x03ced863, 0x00231f93, 0x41fa0a33,
  0x2b5a7063, 0x00249f13, 0x01c35863, 0x406e0333, 0x408f0433, 0x1140006f, 0x41c30333, 0x41e40433,
  0x1080006f, 0x41cf0fb3, 0x035fdc63, 0x002e9f13, 0x01df0f33, 0x41ea0a33, 0x275a7463, 0x00249f13,
  0x009f0f33, 0x000fd863, 0x41f00333, 0x408f0433, 0x0d80006f, 0x000f8313, 0x41e40433, 0x0cc0006f,
  0x00600e93, 0x03df0e33, 0x41ca0a33, 0x235a7a63, 0x03d48e33, 0x408e0433, 0x001a9e93, 0x41fe8333,
  0x0a80006f, 0x01538e33, 0x001e5e13, 0x035e5e33
]
lemma len_code1 : code1.length = 60 := rfl

def code2 : List (BitVec 32) := [
  0x035e0eb3, 0x41d38fb3, 0x03fe0f33, 0x41ea0a33, 0x215a7063, 0x029e0f33, 0x01dfd863, 0x408f0433,
  0x41fe8333, 0x0740006f, 0x41e40433, 0x41df8333, 0x0680006f, 0x00131393, 0x001a9e13, 0x41c38333,
  0x006ace63, 0x01530eb3, 0x41da0a33, 0x1d5a7263, 0x40940433, 0x04604263, 0x1980006f, 0x41c30333,
  0x03535063, 0x00638eb3, 0x41da0a33, 0x1b5a7263, 0x00149e93, 0x00034e63, 0x41d40433, 0x01c0006f,
  0x001e1e13, 0x41530eb3, 0xe95ec2e3, 0xea5ff06f, 0x40600333, 0x408e8433, 0x002a1e13, 0x41c303b3,
  0x0343d063, 0x00730eb3, 0x41da8ab3, 0x154af263, 0x00141e93, 0x41d484b3, 0xe27042e3, 0x1540006f,
  0x41438eb3, 0x034ed463, 0x01d38e33, 0x41da03b3, 0x006e0e33, 0x41ca8ab3, 0x00141e93, 0x008e8eb3,
  0x409e84b3, 0xdf4aece3, 0x1080006f, 0x414e8f33
]
lemma len_code2 : code2.length = 60 := rfl

def code3 : List (BitVec 32) := [
  0x034f5463, 0x01d38e33, 0x006e0e33, 0x41ca8ab3, 0x00141e93, 0x008e8eb3, 0x41d484b3, 0x000f0393,
  0xdd4ae6e3, 0x0dc0006f, 0x001e1f93, 0x09f3da63, 0x03ced863, 0x00239f93, 0x41fa8ab3, 0x0d4af263,
  0x00241f13, 0x01c3d863, 0x407e03b3, 0x409f04b3, 0xd9dff06f, 0x41c383b3, 0x41e484b3, 0xd91ff06f,
  0x41cf0fb3, 0x034fdc63, 0x002e9f13, 0x01df0f33, 0x41ea8ab3, 0x094af663, 0x00241f13, 0x008f0f33,
  0x000fd863, 0x41f003b3, 0x409f04b3, 0xd61ff06f, 0x000f8393, 0x41e484b3, 0xd55ff06f, 0x00600e93,
  0x03df0e33, 0x41ca8ab3, 0x054afc63, 0x03d40e33, 0x409e04b3, 0x001a1e93, 0x41fe83b3, 0xd31ff06f,
  0x01430e33, 0x001e5e13, 0x034e5e33, 0x034e0eb3, 0x41d30fb3, 0x03fe0f33, 0x41ea8ab3, 0x034af263,
  0x028e0f33, 0x01dfd863, 0x409f04b3, 0x41fe83b3
]
lemma len_code3 : code3.length = 60 := rfl

def code4 : List (BitVec 32) := [
  0xcfdff06f, 0x41e484b3, 0x41df83b3, 0xcf1ff06f, 0x00040e1b, 0x41c40933, 0x42095913, 0x01c5b023,
  0x0125b423, 0x00100293, 0x00000513, 0x00000073, 0x00048e1b, 0x41c48933, 0x42095913, 0x01c5b023,
  0x0125b423, 0x00100293, 0x00000513, 0x00000073, 0x00040e13, 0xfe9ff06f
]
lemma len_code4 : code4.length = 22 := rfl

def image : Riscv.Image where
  code := code0 ++ code1 ++ code2 ++ code3 ++ code4
  data := []

lemma image_code_length : image.code.length = 262 := by
  simp only [image, List.length_append, len_code0, len_code1, len_code2, len_code3, len_code4]
lemma image_data_length : image.data.length = 0 := rfl
lemma image_byteSize : image.byteSize = 1048 := by unfold Riscv.Image.byteSize; rw [image_code_length]; rfl

lemma get_code0 (k : Nat) (hk : k < 60) :
    image.code[k]? = code0[k]? := by
  unfold image
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [len_code0]; omega)]

lemma get_code1 (k : Nat) (hk : k < 60) :
    image.code[60 + k]? = code1[k]? := by
  unfold image
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [len_code0]; omega), len_code0]
  rw [List.getElem?_append_left (by rw [len_code1]; omega)]
  congr 1; omega

lemma get_code2 (k : Nat) (hk : k < 60) :
    image.code[120 + k]? = code2[k]? := by
  unfold image
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [len_code0]; omega), len_code0]
  rw [List.getElem?_append_right (by rw [len_code1]; omega), len_code1]
  rw [List.getElem?_append_left (by rw [len_code2]; omega)]
  congr 1; omega

lemma get_code3 (k : Nat) (hk : k < 60) :
    image.code[180 + k]? = code3[k]? := by
  unfold image
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [len_code0]; omega), len_code0]
  rw [List.getElem?_append_right (by rw [len_code1]; omega), len_code1]
  rw [List.getElem?_append_right (by rw [len_code2]; omega), len_code2]
  rw [List.getElem?_append_left (by rw [len_code3]; omega)]
  rw [show 180 + k - 60 - 60 - 60 = k by omega]

lemma get_code4 (k : Nat) (hk : k < 22) :
    image.code[240 + k]? = code4[k]? := by
  unfold image
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [len_code0]; omega), len_code0]
  rw [List.getElem?_append_right (by rw [len_code1]; omega), len_code1]
  rw [List.getElem?_append_right (by rw [len_code2]; omega), len_code2]
  rw [List.getElem?_append_right (by rw [len_code3]; omega), len_code3]
  rw [show 240 + k - 60 - 60 - 60 - 60 = k by omega]

end HermiteSVP.Mid2S
